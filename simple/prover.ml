let () = Printexc.record_backtrace true

open Expr

let ty_of_string s = Parser.ty Lexer.token (Lexing.from_string s)
let tm_of_string s = Parser.tm Lexer.token (Lexing.from_string s)

type context = (var * ty) list
type sequent = context * ty

exception Type_error


let rec string_of_ty t = 
  match t with
  | TVar(v) -> v
  | Arr(t1, t2) -> "(" ^ string_of_ty t1 ^ " => " ^ string_of_ty t2 ^ ")"
  | And(t1, t2) -> "(" ^ string_of_ty t1 ^ " /\\ " ^ string_of_ty t2 ^ ")"
  | Or (t1, t2) -> "(" ^ string_of_ty t1 ^ " \\/ " ^ string_of_ty t2 ^ ")"
  | Top -> "T"
  | Bottom -> "_"
  | Nat -> "Nat"

let rec string_of_tm term =
  match term with
  | Var e -> e
  | App (t1, t2) -> "(" ^ string_of_tm t1 ^ " " ^ string_of_tm t2 ^ ")"
  | Abs (t1, ty, t2) -> "(fun (" ^ t1 ^ " : " ^ string_of_ty ty ^ ") -> " ^ string_of_tm t2 ^ ")"
  | Pair (t1, t2) -> "(" ^ string_of_tm t1 ^ ", " ^ string_of_tm t2 ^ ")"
  | Fst t -> "fst(" ^ string_of_tm t ^ ")"
  | Snd t -> "snd(" ^ string_of_tm t ^ ")"
  | Left (t, ty) -> "left(" ^ string_of_tm t ^ ", " ^ string_of_ty ty ^ ")"
  | Right (ty, t) -> "right(" ^ string_of_ty ty ^ ", " ^ string_of_tm t ^ ")"
  | Case (t, x, u, y, v) -> "case " ^ string_of_tm t ^ " of " ^ x ^ " -> " ^ string_of_tm u ^ " | " ^ y ^ " -> " ^ string_of_tm v
  | Unit -> "()"
  | Absurde (t, ty) -> "absurd(" ^ string_of_tm t ^ ", " ^ string_of_ty ty ^ ")"
  | Zero -> "zero"
  | Suc t -> "suc(" ^ string_of_tm t ^ ")"
  | Rec (n, z, s) -> "rec(" ^ string_of_tm n ^ ", " ^ string_of_tm z ^ ", " ^ string_of_tm s ^ ")"


let comp = Abs ("f", Arr (TVar "A", TVar "B"), Abs ("g", Arr (TVar "B", TVar "C"), Abs ("x", TVar "A", App (Var "g", App (Var "f", Var "x")))))
let test_infer_type_1 = Abs ("f", TVar "A", Var "x")
let test_infer_type_2 = Abs ("f", TVar "A", Abs ("x", TVar "B", App(Var "f", Var "x")))
let test_infer_type_3 = Abs ("f", Arr (TVar "A", TVar "B"), Abs ("x", TVar "B", App(Var "f", Var "x")))

(* print_endline (string_of_ty (infer_type [] test_infer_type_3)) *)

(* let rec check_type ctx term tpe =
  if tpe = infer_type ctx term then () else raise Type_error


let () = 
  check_type [] (Abs("x", TVar("A"), Var("x"))) (Arr(TVar("A"), TVar("A")))
  (* check_type [] (Abs("x", TVar("A"), Var("x"))) (Arr(TVar("B"), TVar("B"))) *)
  check_type [] (Var("x")) (TVar("A")); *)

let rec infer_type ctx term = 
  match term with
  | Var x ->(try List.assoc x ctx with Not_found -> raise Type_error)
  | App (t1, t2) -> (match infer_type ctx t1 with
                      | Arr (ty1, ty2) -> check_type ctx t2 ty1; ty2
                      | _ -> raise Type_error)
  | Abs (v, ty, t2) -> Arr (ty, infer_type ((v, ty) :: ctx) t2)
  | Pair (t1, t2) -> And (infer_type ctx t1, infer_type ctx t2)
  | Fst t -> (match infer_type ctx t with
              | And (ty1, _) -> ty1
              | _ -> raise Type_error)
  | Snd t -> (match infer_type ctx t with
              | And (_, ty2) -> ty2
              | _ -> raise Type_error)
  | Unit -> Top
  | Left (t, b) -> Or (infer_type ctx t, b)
  | Right (a, t) -> Or (a, infer_type ctx t)
  | Case (t, x, u, y, v) -> (match infer_type ctx t with
                            | Or (a, b) -> let c = infer_type ((x, a) :: ctx) u in check_type ((y, b) :: ctx) v c; c
                            | _ -> raise Type_error)
  | Absurde (t, b) -> check_type ctx t Bottom; b
  | Zero -> Nat
  | Suc t -> check_type ctx t Nat; Nat
  | Rec (n, z, s) -> check_type ctx n Nat;
      let a = infer_type ctx z in
      check_type ctx s (Arr (Nat, Arr (a, a))); a
      

and check_type ctx term expected_ty =
  if infer_type ctx term <> expected_ty then raise Type_error


let string_of_ctx ctx = 
  let string_of_ctx_aux elem = match elem with
  | (var, ty) -> var ^ " : " ^ string_of_ty ty
  in String.concat " , " (List.map string_of_ctx_aux ctx)
    
let string_of_seq seq = match seq with
  | (ctx, ty) -> string_of_ctx ctx ^ " |- " ^ string_of_ty ty 


let rec fv = function
  | Var x -> [x]
  | App (t, u) | Pair (t, u) -> fv t @ fv u
  | Abs (x, _, t) -> List.filter ((<>) x) (fv t)
  | Fst t -> fv t
  | Snd t -> fv t
  | Left (t, _) -> fv t
  | Right (_, t) -> fv t
  | Absurde (t, _) -> fv t
  | Suc t -> fv t
  | Case (t, x, u, y, v) -> fv t @ List.filter ((<>) x) (fv u) @ List.filter ((<>) y) (fv v)
  | Unit | Zero -> []
  | Rec (n, z, s) -> fv n @ fv z @ fv s

let fresh =
  let c = ref 0 in
  fun base avoid ->
    let rec loop () =
      incr c;
      let candidate = base ^ "_" ^ string_of_int !c in
      if List.mem candidate avoid then loop () else candidate
    in
    if List.mem base avoid then loop () else base

(* t[u/x] *)
let rec subst x u t =
  match t with
  | Var y -> if y = x then u else Var y
  | App (t1, t2) -> App (subst x u t1, subst x u t2)
  | Pair (t1, t2) -> Pair (subst x u t1, subst x u t2)
  | Fst t1 -> Fst (subst x u t1)
  | Snd t1 -> Snd (subst x u t1)
  | Left (t1, b) -> Left (subst x u t1, b)
  | Right (a, t1) -> Right (a, subst x u t1)
  | Absurde (t1, a) -> Absurde (subst x u t1, a)
  | Unit -> Unit
  | Zero -> Zero
  | Suc t1 -> Suc (subst x u t1)
  | Rec (n, z, s) -> Rec (subst x u n, subst x u z, subst x u s)
  | Abs (y, a, body) -> if y = x then Abs (y, a, body)
  else let avoid = x :: fv u @ fv body in
    if List.mem y (fv u) then
      let y' = fresh y avoid in Abs (y', a, subst x u (subst y (Var y') body))
    else Abs (y, a, subst x u body)
  | Case (scrut, y, t1, z, t2) ->
      let scrut' = subst x u scrut in
      let subst_branch v body =
        if v = x then (v, body)
        else if List.mem v (fv u) then
          let v' = fresh v (x :: fv u @ fv body) in
          (v', subst x u (subst v (Var v') body))
        else
          (v, subst x u body)
      in
      let y', t1' = subst_branch y t1 in
      let z', t2' = subst_branch z t2 in
      Case (scrut', y', t1', z', t2')


let rec step = function
  (* Beta réduction *)
  | App (Abs (x, _, t), u) -> Some (subst x u t)
  | Fst (Pair (t, _)) -> Some t
  | Snd (Pair (_, u)) -> Some u
  | Case (Left (t, _), x, u, _, _) -> Some (subst x t u)
  | Case (Right (_, t), _, _, y, v) -> Some (subst y t v)
  | Rec (Zero, z, _) -> Some z
  | Rec (Suc n, z, s) -> Some (App (App (s, n), Rec (n, z, s)))

  | App (t, u) -> (match step t with
                  | Some t' -> Some (App (t', u))
                  | None -> Option.map (fun u' -> App (t, u')) (step u))
  | Abs (x, a, t) -> Option.map (fun t' -> Abs (x, a, t')) (step t)
  | Pair (t, u) -> (match step t with
                    | Some t' -> Some (Pair (t', u))
                    | None -> Option.map (fun u' -> Pair (t, u')) (step u))
  | Fst t -> Option.map (fun t' -> Fst t') (step t)
  | Snd t -> Option.map (fun t' -> Snd t') (step t)
  | Left (t, b) -> Option.map (fun t' -> Left (t', b)) (step t)
  | Right (a, t) -> Option.map (fun t' -> Right (a, t')) (step t)
  | Case (t, x, u, y, v) -> (match step t with
                            | Some t' -> Some (Case (t', x, u, y, v))
                            | None -> (match step u with
                                        | Some u' -> Some (Case (t, x, u', y, v))
                                        | None -> Option.map (fun v' -> Case (t, x, u, y, v')) (step v)))
  | Absurde (t, a) -> Option.map (fun t' -> Absurde (t', a)) (step t)
  | Suc t -> Option.map (fun t' -> Suc t') (step t)
  | Rec (n, z, s) -> (match step n with
                      | Some n' -> Some (Rec (n', z, s))
                      | None -> (match step z with
                                | Some z' -> Some (Rec (n, z', s))
                                | None -> Option.map (fun s' -> Rec (n, z, s')) (step s)))
  | Var _ -> None
  | Unit -> None
  | Zero -> None

let rec reduce t =
  match step t with
  | Some t' -> reduce t'
  | None -> t


let rec nat_of_int n = 
  if n <= 0 then Zero else Suc (nat_of_int (n - 1))

let log log_file line =
  match log_file with
  | None -> ()
  | Some path ->
      let oc = open_out_gen [Open_append; Open_creat; Open_text] 0o666 path in
      output_string oc (line ^ "\n");
      close_out oc


let rec load_proof name =
  let path = "proofs/" ^ name ^ ".proof" in
  if not (Sys.file_exists path) then
    failwith ("Proof file not found: " ^ path)
  else
    let ic = open_in path in
    let formula = input_line ic in
    let a = ty_of_string formula in
    let t = prove ic None [] a in
    close_in ic;
    assert (infer_type [] t = a);
    (a, t)

and prove ic log_file env a =
  print_endline (string_of_seq (env, a));
  print_string "? "; flush_all ();
  let error e = print_endline e;
    if ic = stdin then prove ic log_file env a
    else failwith ("Proof check failed: " ^ e)
  in
  let line = input_line ic in
  if ic <> stdin then print_endline line;
  let cmd, arg =
    let n = try String.index line ' ' with Not_found -> String.length line in
    let c = String.sub line 0 n in
    let a = String.sub line n (String.length line - n) |> String.trim in
    c, a
  in
  match cmd with
  | "intro" ->
     (match a with
       | Arr (a, b) ->
          if arg = "" then error "Please provide an argument for intro." else (log log_file line;
            let x = arg in
            let t = prove ic log_file ((x, a) :: env) b in
            Abs (x, a, t))
       | And (a, b) -> log log_file line;
          let t = prove ic log_file env a in
          let u = prove ic log_file env b in
          Pair (t, u)
       | Top -> log log_file line; Unit
       | _ -> error "Don't know how to introduce this."
     )
  | "exact" ->
     let t = tm_of_string arg in
     if infer_type env t <> a then error "Not the right type."
     else begin
       log log_file line;
       t
     end
  | "elim" ->
     if arg = "" then error "Please provide an argument for elim." else
     (match List.assoc_opt arg env with
       | Some (Arr (b, c)) ->
          if c <> a then error "The conclusion does not match the goal."
          else (log log_file line;
            let u = prove ic log_file env b in
            App (Var arg, u))
       | Some (Or (b, c)) -> log log_file line;
          let u = prove ic log_file ((arg, b) :: env) a in
          let v = prove ic log_file ((arg, c) :: env) a in
          Case (Var arg, arg, u, arg, v)
       | Some Bottom -> log log_file line; Absurde (Var arg, a)
       | Some Nat -> log log_file line;
        let z = prove ic log_file env a in
        let s = prove ic log_file env (Arr (Nat, Arr (a, a))) in
        Rec (Var arg, z, s)
       | Some _ -> error "The variable cannot be eliminated."
       | None -> error ("Unknown variable: " ^ arg)
     )
  | "cut" ->
     if arg = "" then error "Please provide a formula for cut." else 
      (log log_file line;
       let b = ty_of_string arg in
       let t = prove ic log_file env (Arr (b, a)) in
       let u = prove ic log_file env b in App (t, u))
  | "fst" ->
     if arg = "" then error "Please provide an argument for fst." else
     (match List.assoc_opt arg env with
       | Some (And (b, _)) ->
          if b <> a then error "Fst does not match the goal."
          else (log log_file line;
            Fst (Var arg))
       | Some _ -> error "The variable does not have a conjunction type."
       | None -> error ("Unknown variable: " ^ arg)
     )
  | "snd" ->
     if arg = "" then error "Please provide an argument for snd." else
     (match List.assoc_opt arg env with
       | Some (And (_, c)) ->
          if c <> a then error "Snd does not match the goal."
          else (log log_file line;
            Snd (Var arg))
       | Some _ -> error "The variable does not have a conjunction type."
       | None -> error ("Unknown variable: " ^ arg)
     )
  | "left" -> (match a with
       | Or (b, c) -> log log_file line;
          let t = prove ic log_file env b in
          Left (t, c)
       | _ -> error "The goal is not a disjunction.")
  | "right" -> (match a with
       | Or (b, c) -> log log_file line;
          let t = prove ic log_file env c in
          Right (b, t)
       | _ -> error "The goal is not a disjunction.")
  | "zero" -> (match a with
       | Nat -> log log_file line; Zero
       | _ -> error "The goal is not Nat.")
  | "suc" -> (match a with
       | Nat -> log log_file line; let t = prove ic log_file env Nat in Suc t
       | _ -> error "The goal is not Nat.")
  | "use" -> if arg = "" then error "Please provide a proof name for use." else
     (try
        let def_ty, def_tm = load_proof arg in
        log log_file line;
        let rest = prove ic log_file ((arg, def_ty) :: env) a in
        App (Abs (arg, def_ty, rest), def_tm)
      with Failure msg -> error msg)
  | cmd -> error ("Unknown command: " ^ cmd)
    
(* TESTS *)

(* infer_type [] (Abs("f", Arr(TVar("A"), TVar("B")), Abs("g", Arr(TVar("B"), TVar("C")), Abs("x", TVar("A"), App(Var "g", App (Var "f", Var "x")))))) *)
(* infer_type [] (Abs("f", TVar("A"), Var("x"))) *)
(* infer_type [] (Abs("f", TVar("A"), Abs("x", TVar("B"), App(Var("f"), Var("x"))))) *)
(* infer_type [] (Abs("f", Arr(TVar("A"), TVar("B")), Abs("x", TVar("B"), App(Var("f"), Var("x"))))) *)

let () = print_endline (string_of_tm (Abs("f", Arr(TVar("A"), TVar("B")), Abs("x", TVar("A"), App(Var("f"), Var("x"))))))

let () = print_endline (string_of_ty (Arr(Arr(TVar("A"), TVar("B")), Arr(TVar("A"), TVar("C")))))
    
let and_comm = Abs ("p", And (TVar "A", TVar "B"), Pair (Snd (Var "p"), Fst (Var "p")))
let () = print_endline (string_of_ty (infer_type [] and_comm))

let top_ex = Abs ("f", Arr (Top, TVar "A"), App (Var "f", Unit))
let () = print_endline (string_of_ty (infer_type [] top_ex))

let disj_comm = Abs ("d", Or (TVar "A", TVar "B"), Case (Var "d", "x", Right (TVar "B", Var "x"), "y", Left (Var "y", TVar "A")))
let () = print_endline (string_of_ty (infer_type [] disj_comm))

let incoh_elim = Abs ("p", And (TVar "A", Arr (TVar "A", Bottom)), Absurde (App (Snd (Var "p"), Fst (Var "p")), TVar "B"))
let () = print_endline (string_of_ty (infer_type [] incoh_elim))

let () =
  let l = [ "A => B"; "A ⇒ B"; "A /\\ B"; "A ∧ B"; "T"; "A \\/ B"; "A ∨ B"; "_"; "not A"; "¬ A"]
  in List.iter (fun s -> Printf.printf "the parsing of %S is %s\n%!" s (string_of_ty (ty_of_string s)) ) l

let () =
  let l = ["t u v"; "fun (x : A) -> t"; "λ (x : A) → t"; "(t , u)"; "fst(t)"; "snd(t)"; "()"; "case t of x -> u | y -> v"; "left(t,B)"; "right(A,t)"; "absurd(t,A)"]
  in List.iter (fun s -> Printf.printf "the parsing of %S is %s\n%!" s (string_of_tm (tm_of_string s))) l

let example_ctx = [ ("x", Arr (TVar "A", TVar "B")); ("y", And (TVar "A", TVar "B")); ("Z", Top)] 
let () = print_endline (string_of_ctx example_ctx)

let example_seq = ([("x", Arr (TVar "A", TVar "B")); ("y", TVar "A")], TVar "B")
let () = print_endline (string_of_seq example_seq)

let add = Abs ("n", Nat, Abs ("m", Nat, Rec (Var "n", Var "m", Abs ("k", Nat, Abs ("acc", Nat, Suc (Var "acc"))))))

let res = reduce (App (App (add, nat_of_int 6), nat_of_int 5))
let () = print_endline (string_of_tm res)

let () =
  let _, add = load_proof "add" in
  let _, mul = load_proof "mult" in
  let _, exp = load_proof "exp" in
  let r1 = reduce (App (App (add, nat_of_int 6), nat_of_int 5)) in
  let r2 = reduce (App (App (mul, nat_of_int 3), nat_of_int 4)) in
  let r3 = reduce (App (App (exp, nat_of_int 2), nat_of_int 3)) in
  print_endline (string_of_tm r1);
  print_endline (string_of_tm r2);
  print_endline (string_of_tm r3)

let () =
  print_string "Check a proof file? (y/n): "; flush_all ();
  let ans = input_line stdin |> String.trim |> String.lowercase_ascii in
  let ic, log_file =
    if ans = "y" || ans = "yes" then begin
      print_string "Enter proof name (proofs/<name>.proof): "; flush_all ();
      let name = input_line stdin |> String.trim in
      (open_in ("proofs/" ^ name ^ ".proof"), None)
    end else begin
      print_string "Save proof? (y/n): "; flush_all ();
      let save_ans = input_line stdin |> String.trim |> String.lowercase_ascii in
      if save_ans = "y" || save_ans = "yes" then begin
        print_string "Enter proof name (proofs/<name>.proof): "; flush_all ();
        let name = input_line stdin |> String.trim in
        (stdin, Some ("proofs/" ^ name ^ ".proof"))
      end else
        (stdin, None)
    end
  in
  if ic = stdin then print_endline "Please enter the formula to prove:";
  let formula = input_line ic in
  let a = ty_of_string formula in
  (match log_file with
   | Some path ->
       let oc = open_out path in
       output_string oc (formula ^ "\n");
       close_out oc
   | None -> ());
  print_endline "Let's prove it.";
  let t = prove ic log_file [] a in
  if ic <> stdin then close_in ic;
  print_endline "done.";
  print_endline "Proof term is";
  print_endline (string_of_tm t);
  print_string "Typechecking... "; flush_all ();
  assert (infer_type [] t = a);
  print_endline "ok."