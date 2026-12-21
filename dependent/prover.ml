open Expr

let of_string s = Parser.expr Lexer.token (Lexing.from_string s)

let () = Printexc.record_backtrace true

type context = (var * (expr * expr option)) list

exception Type_error of string

(* Fill me in! *)
let rec to_string = function
  | Type -> "Type"
  | Var x -> x
  | App (e1, e2) -> "(" ^ to_string e1 ^ " " ^ to_string e2 ^ ")"
  | Abs (x, a, b) -> "(fun (" ^ x ^ " : " ^ to_string a ^ ") -> " ^ to_string b ^ ")"
  | Pi (x, a, b) -> "((" ^ x ^ " : " ^ to_string a ^ ") -> " ^ to_string b ^ ")"
  | Nat -> "Nat"
  | Z -> "Z"
  | S t -> "(S " ^ to_string t ^ ")"
  | Ind (p, z, s, n) -> "Ind " ^ to_string p ^ " " ^ to_string z ^ " " ^ to_string s ^ " " ^ to_string n
  | Eq (t, u) -> "(" ^ to_string t ^ " = " ^ to_string u ^ ")"
  | Refl t -> "(Refl " ^ to_string t ^ ")"
  | J (p, r, x, y, e) -> "J " ^ to_string p ^ " " ^ to_string r ^ " " ^ to_string x ^ " " ^ to_string y ^ " " ^ to_string e

let counter = ref 0
let c = ref 0 

let fresh_var () =
  counter := !counter + 1;
  "x" ^ string_of_int (!counter) 

let rec subst x t u =
  match u with
  | Type -> Type
  | Var y -> if y = x then t else Var y
  | App (e1, e2) -> App (subst x t e1, subst x t e2)
  | Abs (y, a, b) ->
      let a' = subst x t a in
      let y' = fresh_var () in
      let b' = subst y (Var y') b in
      let b'' = if y = x then b' else subst x t b' in
      Abs (y', a', b'')
  | Pi (y, a, b) ->
      let a' = subst x t a in
      let y' = fresh_var () in
      let b' = subst y (Var y') b in
      let b'' = if y = x then b' else subst x t b' in
      Pi (y', a', b'')
  | Nat -> Nat
  | Z -> Z
  | S e -> S (subst x t e)
  | Ind (p, z, s, n) ->
      Ind (subst x t p, subst x t z, subst x t s, subst x t n)
  | Eq (t1, t2) -> Eq (subst x t t1, subst x t t2)
  | Refl e -> Refl (subst x t e)
  | J (p, r, a, b, e) -> J (subst x t p, subst x t r, subst x t a, subst x t b, subst x t e)


let rename_for_save t =
  let fresh () = incr c; "s" ^ string_of_int !c in
  let rec go = function
    | Type -> Type
    | Var x -> Var x
    | App (e1, e2) -> App (go e1, go e2)
    | Abs (y, a, b) ->
        let y' = fresh () in
        Abs (y', go a, go (subst y (Var y') b))
    | Pi (y, a, b) ->
        let y' = fresh () in
        Pi (y', go a, go (subst y (Var y') b))
    | Nat -> Nat
    | Z -> Z
    | S e -> S (go e)
    | Ind (p, z, s, n) -> Ind (go p, go z, go s, go n)
    | Eq (t1, t2) -> Eq (go t1, go t2)
    | Refl e -> Refl (go e)
    | J (p, r, a, b, e) -> J (go p, go r, go a, go b, go e)
  in
  go t

let string_of_context ctx =
  let string_of_entry (x, (a, v)) =
    match v with
    | None -> x ^ " : " ^ to_string a
    | Some t -> x ^ " : " ^ to_string a ^ " = " ^ to_string t
  in String.concat "\n" (List.map string_of_entry ctx)

let rec normalize ctx = function
  | Type -> Type
  | Var x -> (match List.assoc_opt x ctx with
              | Some (_, Some v) -> normalize ctx v
              | _ -> Var x)
  | App (e1, e2) ->
      let e1' = normalize ctx e1 in
      let e2' = normalize ctx e2 in
      (match e1' with
       | Abs (x, _, b) -> normalize ctx (subst x e2' b)
       | _ -> App (e1', e2'))
  | Abs (x, a, b) ->
      let a' = normalize ctx a in
      let b' = normalize ((x, (a', None)) :: ctx) b in
      Abs (x, a', b')
  | Pi (x, a, b) ->
      let a' = normalize ctx a in
      let b' = normalize ((x, (a', None)) :: ctx) b in
      Pi (x, a', b')
  | Nat -> Nat
  | Z -> Z
  | S t -> S (normalize ctx t)
  | Ind (p, z, s, n) -> (match normalize ctx n with
                        | Z -> normalize ctx z
                        | S k -> normalize ctx (App (App (s, k), Ind (p, z, s, k)))
                        | n' -> Ind (normalize ctx p, normalize ctx z, normalize ctx s, n'))
  | Eq (t, u) -> Eq (normalize ctx t, normalize ctx u)
  | Refl t -> Refl (normalize ctx t)
  | J (p, r, x, y, e) ->
      let p1 = normalize ctx p in
      let r1 = normalize ctx r in
      let x1 = normalize ctx x in
      let y1 = normalize ctx y in
      let e1 = normalize ctx e in
      (match e1 with
       | Refl _ -> normalize ctx (App (r1, x1))
       | _ -> J (p1, r1, x1, y1, e1))

let rec alpha e1 e2 =
  match e1, e2 with
  | Type, Type -> true
  | Var x, Var y -> x = y
  | App (t1, u1), App (t2, u2) -> alpha t1 t2 && alpha u1 u2
  | Abs (x1, a1, b1), Abs (x2, a2, b2) -> alpha a1 a2 &&
      let z = fresh_var () in
      alpha (subst x1 (Var z) b1) (subst x2 (Var z) b2)
  | Pi (x1, a1, b1), Pi (x2, a2, b2) -> alpha a1 a2 &&
      let z = fresh_var () in
      alpha (subst x1 (Var z) b1) (subst x2 (Var z) b2)
  | Nat, Nat -> true
  | Z, Z -> true
  | S t1, S t2 -> alpha t1 t2
  | Ind (p1, z1, s1, n1), Ind (p2, z2, s2, n2) ->
      alpha p1 p2 && alpha z1 z2 && alpha s1 s2 && alpha n1 n2
  | Eq (t1, u1), Eq (t2, u2) -> alpha t1 t2 && alpha u1 u2
  | Refl t1, Refl t2 -> alpha t1 t2
  | J (p1, r1, x1, y1, e1), J (p2, r2, x2, y2, e2) -> alpha p1 p2 && alpha r1 r2 && alpha x1 x2 && alpha y1 y2 && alpha e1 e2
  | _, _ -> false

let conv ctx e1 e2 =
  alpha (normalize ctx e1) (normalize ctx e2)

let rec infer ctx = function
  | Type -> Type
  | Var x -> (match List.assoc_opt x ctx with
              | Some (a, _) -> a
              | None -> raise (Type_error ("Unknown variable: " ^ x)))
  | App (e1, e2) -> (match normalize ctx (infer ctx e1) with
       | Pi (x, a, b) -> let a' = infer ctx e2 in
                          if not (conv ctx a a') then
                            raise (Type_error ("Expected argument of type " ^ to_string a ^ " but got " ^ to_string a' ));
                            subst x e2 b
       | t -> raise (Type_error ("Expected a function type, got " ^ to_string t)))
  | Abs (x, a, b) -> check ctx a Type;
      let b_ty = infer ((x, (a, None)) :: ctx) b in
      Pi (x, a, b_ty)
  | Pi (x, a, b) -> check ctx a Type;
      check ((x, (a, None)) :: ctx) b Type; Type
  | Nat -> Type
  | Z -> Nat
  | S t -> check ctx t Nat; Nat
  | Ind (p, z, s, n) ->
      check ctx p (Pi (fresh_var (), Nat, Type));
      check ctx z (App (p, Z));
      let k = fresh_var () in
      check ctx s (Pi (k, Nat, Pi (fresh_var (), App (p, Var k), App (p, S (Var k)))));
      check ctx n Nat;
      App (p, n)
  | Eq (t, u) -> let a = infer ctx t in
      check ctx u a; Type
  | Refl t -> let _ = infer ctx t in Eq (t, t)
  | J (p, r, x, y, e) -> let a = infer ctx x in
      check ctx y a;
      check ctx e (Eq (x, y));
      let vx = fresh_var () in
      let vy = fresh_var () in
      let ve = fresh_var () in
      let p_ty = Pi (vx, a, Pi (vy, a, Pi (ve, Eq (Var vx, Var vy), Type))) in
      check ctx p p_ty;
      let vr = fresh_var () in
      let r_ty = Pi (vr, a, App (App (App (p, Var vr), Var vr), Refl (Var vr))) in
      check ctx r r_ty;
      App (App (App (p, x), y), e)

and check ctx e expected =
  let actual = infer ctx e in
  if not (conv ctx actual expected) then
    raise (Type_error ("Expected type " ^ to_string expected ^ " but got " ^ to_string actual))

(* and check ctx e expected =
  let actual = infer ctx e in
  let n_actual = normalize ctx actual in
  let n_expected = normalize ctx expected in
  if not (alpha n_actual n_expected) then
    raise (Type_error (
      "Expected (norm): " ^ to_string n_expected ^
      "\nActual   (norm): " ^ to_string n_actual)) *)

exception Abort

let rec abstract_expr src x = function
  | e when alpha e src -> Var x
  | Type -> Type
  | Var v -> Var v
  | App (e1, e2) -> App (abstract_expr src x e1, abstract_expr src x e2)
  | Abs (v, a, b) ->
      Abs (v, abstract_expr src x a, if v = x then b else abstract_expr src x b)
  | Pi (v, a, b) ->
      Pi (v, abstract_expr src x a, if v = x then b else abstract_expr src x b)
  | Nat -> Nat
  | Z -> Z
  | S t -> S (abstract_expr src x t)
  | Ind (p, z, s, n) ->
      Ind (abstract_expr src x p, abstract_expr src x z,
           abstract_expr src x s, abstract_expr src x n)
  | Eq (t, u) -> Eq (abstract_expr src x t, abstract_expr src x u)
  | Refl t -> Refl (abstract_expr src x t)
  | J (p, r, a, b, e) ->
      J (abstract_expr src x p, abstract_expr src x r,
         abstract_expr src x a, abstract_expr src x b, abstract_expr src x e)

let short_context env =
  String.concat ", "
    (List.map
       (function
         | (x, (_, Some _)) -> x
         | (x, (a, None)) -> x ^ " : " ^ to_string a)
       (List.rev env))

let beta_apply p arg =
  match p with
  | Abs (x, _, body) -> subst x arg body
  | _ -> App (p, arg)


let rec prove env a =
  print_endline "\n────────────────────────────────────────";
  if env <> [] then (print_endline (short_context env);
    print_endline "|-")
  else print_string "|- ";
  print_endline (to_string a);
  print_string "? ";
  flush stdout;
  let line = String.trim (read_line ()) in
  let cmd, arg =
    try
      let n = String.index line ' ' in
      String.sub line 0 n, String.trim (String.sub line (n + 1) (String.length line - n - 1))
    with Not_found -> line, ""
  in
  let retry msg =
    print_endline ("Error: " ^ msg);
    prove env a
  in
  match cmd with
  | "abort" -> raise Abort
  | "norm" -> prove env (normalize env a)
  | "intro" -> (match (match a with Pi _ -> a | _ -> normalize env a) with
                | Pi (x, dom, cod) ->
                    let name = if arg = "" then x else arg in
                    let cod' = if name = x then cod else subst x (Var name) cod in
                    let body = prove ((name, (dom, None)) :: env) cod' in
                    Abs (name, dom, body)
                | _ -> retry "Goal is not a Pi-type.")
  | "exact" -> (try
                  let t = of_string arg in
                  check env t a;
                  t
                with
                | Type_error msg -> retry msg
                | _ -> retry "Could not parse term.")
  | "refl" -> (match normalize env a with
              | Eq (t, u) when conv env t u -> Refl t
              | Eq (t, u) ->
                  retry ("Not convertible: " ^ to_string t ^ " vs " ^ to_string u)
              | _ -> retry "Goal is not an equality.")
  | "zero" -> if conv env a Nat then Z else retry "Goal is not Nat."
  | "suc" -> if conv env a Nat then S (prove env Nat) else retry "Goal is not Nat."
  | "cut" -> (try
                let lemma = of_string arg in
                check env lemma Type;
                print_endline "Proving cut lemma:";
                let pf_lemma = prove env lemma in
                print_endline "Continuing original goal with lemma:";
                let h = fresh_var () in
                let pf_rest = prove ((h, (lemma, None)) :: env) a in
                App (Abs (h, lemma, pf_rest), pf_lemma)
              with
              | Type_error msg -> retry msg
              | _ -> retry "Could not parse lemma type.")
  | "elim" -> (try
                let t = of_string arg in
                match normalize env (infer env t) with
                (* Induction *)
                | Nat ->
                  let k = fresh_var () in
                  let p = Abs (k, Nat, abstract_expr t k a) in
                  print_endline "Base case (Z):";
                  let pz = prove env (beta_apply p Z) in
                  print_endline "Inductive step (S):";
                  let ih = fresh_var () in
                  let step_ty =
                    Pi (k, Nat,
                      Pi (ih, beta_apply p (Var k),
                        beta_apply p (S (Var k))))
                  in
                  let ps = prove env step_ty in
                  Ind (p, pz, ps, t)
                | Pi _ as t_ty ->
                    let rec apply_args acc ty =
                      if conv env ty a then acc
                      else
                        match normalize env ty with
                        | Pi (x, dom, cod) ->
                            print_endline ("Subgoal for argument " ^ x ^ ":");
                            let u = prove env dom in
                            apply_args (App (acc, u)) (subst x u cod)
                        | _ ->
                            failwith ("Cannot match goal with " ^ to_string ty)
                    in
                    (try apply_args t t_ty with Failure msg -> retry msg)

                | other ->
                    retry ("Cannot eliminate term of type " ^ to_string other)
       with
       | Type_error msg -> retry msg
       | _ -> retry "Could not parse term.")
  | "let" -> (try
                let eq_pos = String.index arg '=' in
                let name = String.trim (String.sub arg 0 eq_pos) in
                let rhs = String.trim (String.sub arg (eq_pos + 1) (String.length arg - eq_pos - 1)) in
                let t = of_string rhs in
                let ty = infer env t in
                let body = prove ((name, (ty, Some t)) :: env) a in
                App (Abs (name, ty, body), t)
              with
              | Type_error msg -> retry msg
              | _ -> retry "Usage: let x = <term>")
  | _ -> retry "Unknown tactic (try: intro, exact, refl, elim, cut, let, zero, suc, simplify, abort)"

let proof_path name =
  if Filename.check_suffix name ".proof" then
    if Filename.dirname name = "." then Filename.concat "proofs" name else name
  else
    Filename.concat "proofs" (name ^ ".proof")

let () =
  let env = ref [] in
  let loop = ref true in
  let file = open_out "interactive.proof" in
  let split c s =
    try
      let n = String.index s c in
      String.trim (String.sub s 0 n),
      String.trim (String.sub s (n + 1) (String.length s - (n + 1)))
    with Not_found -> s, ""
  in
  let rec run_cmd line =
    let cmd, arg = split ' ' (String.trim line) in
    match cmd with
    | "assume" ->
      let x, sa = split ':' arg in
      let a = of_string sa in
      check !env a Type;
      env := (x, (a, None)) :: !env;
      print_endline (x ^ " assumed of type " ^ to_string a)
    | "define" ->
      let x, st = split '=' arg in
      let t = of_string st in
      let a = infer !env t in
      env := (x, (a, Some t)) :: !env;
      print_endline (x ^ " defined to " ^ to_string t ^ " of type " ^ to_string a)
    | "context" -> print_endline (string_of_context !env)
    | "type" ->
      let t = of_string arg in
      let a = infer !env t in
      print_endline (to_string t ^ " is of type " ^ to_string a)
    | "check" ->
      let t, a = split '=' arg in
      let t = of_string t in
      let a = of_string a in
      check !env t a;
      print_endline "Ok."
    | "eval" ->
      let t = of_string arg in
      let _ = infer !env t in
      print_endline (to_string (normalize !env t))
    | "prove" ->
      let name, sty = split '=' arg in
      if name = "" || sty = "" then failwith "Usage: prove <name> = <type>";
      let ty = of_string sty in
      check !env ty Type;
      let proof_term = prove !env ty in
      check !env proof_term ty;
      env := (name, (ty, Some proof_term)) :: !env;
      print_endline ("Proof of " ^ name ^ " completed and added to context.")
    | "save" ->
      let name, target = split ' ' arg in
      let path = proof_path (if target = "" then name else target) in
      (match List.assoc_opt name !env with
       | Some (_, Some t) ->
         if not (Sys.file_exists "proofs") then Sys.mkdir "proofs" 0o755;
         let oc = open_out_gen [Open_creat; Open_append; Open_wronly] 0o644 path in
         output_string oc ("define " ^ name ^ " = " ^ to_string (rename_for_save t) ^ "\n");
         close_out oc;
         print_endline ("Saved " ^ name ^ " to " ^ path)
       | Some (_, None) ->
         print_endline ("Error: " ^ name ^ " has no definition to save.")
       | None ->
         print_endline ("Error: Unknown variable " ^ name))
    | "import" ->
      let path = proof_path arg in
      if not (Sys.file_exists path) then
        failwith ("File not found: " ^ path);
      let ic = open_in path in
      (try
         while true do
           let l = input_line ic in
           if String.trim l <> "" && (String.trim l).[0] <> '#' then
             run_cmd l
         done
       with End_of_file -> close_in ic);
      print_endline ("Imported " ^ path)
    | "exit" -> loop := false
    | "" | "#" -> ()
    | cmd -> print_endline ("Unknown command: " ^ cmd)
  in
  while !loop do
    try
      print_string "? ";
      flush_all ();
      let line = input_line stdin in
      output_string file (line ^ "\n");
      print_endline line;
      run_cmd line
    with
    | End_of_file -> loop := false
    | Abort -> print_endline "Proof aborted."
    | Failure err -> print_endline ("Error: " ^ err ^ ".")
    | Type_error err -> print_endline ("Typing error :" ^ err ^ ".")
    | Parsing.Parse_error -> print_endline "Parsing error."
  done;
  close_out file;
  print_endline "Bye."