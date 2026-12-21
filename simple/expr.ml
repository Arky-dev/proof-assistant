type tvar = string
type var = string

type ty =
  | TVar of tvar
  | Arr of ty*ty
  | And of ty * ty
  | Or of ty * ty
  | Top
  | Bottom
  | Nat

type tm =
  | Var of var
  | App of tm * tm
  | Abs of var * ty * tm
  | Pair of tm * tm
  | Fst of tm
  | Snd of tm
  | Left of tm * ty
  | Right of ty * tm
  | Case of tm * var * tm * var * tm
  | Absurde of tm * ty
  | Unit
  | Zero
  | Suc of tm
  | Rec of tm * tm * tm 

