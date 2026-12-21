# Proof Assistant 

This project is a small proof assistant written in **OCaml**, built for [Samuel Mimram's course project](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/TD/4.prover.html) at **École Polytechnique**.

### Main work
- **Simple types** (`simple/`): functions, conjunction, disjunction, truth, falsity and natural numbers, with reduction and proof reuse.
- **Dependent types** (`dependent/`): Π-types, natural numbers with induction, equality elimination with `J`, and definitions you can save and import.
- **Interactive proving**: build proofs step by step with tactics; each finished proof is checked again by the type checker.

### How to use
```bash
cd simple      # or: cd dependent
dune build
dune exec ./prover.exe
```

The simple prover runs a few demos, then asks whether to check a saved proof or start a new one. Proofs live in `proofs/`.

### Implemented tactics
- **Simple** — `intro`, `exact`, `elim`, `cut`, `fst`, `snd`, `left`, `right`, `zero`, `suc`, `use`
- **Dependent** — `intro`, `exact`, `elim`, `cut`, `refl`, `zero`, `suc`, `let`, `norm`, `abort`

### Example (for the dependent case)
```
? prove id = Pi (A : Type) -> A => A
? intro A
? intro x
? exact x
? eval id Nat Z
Z
```