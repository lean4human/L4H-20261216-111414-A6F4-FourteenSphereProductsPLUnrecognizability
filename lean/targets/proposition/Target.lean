import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Computability.RE
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

abbrev Facets37161 := Finset (Finset ℕ)
abbrev Code37161 := List (List ℕ)

def read37161 (w : Code37161) : Facets37161 :=
  (w.map List.toFinset).toFinset

def move37161 (d : ℕ) (K L : Facets37161) : Prop :=
  ∃ (A B : Finset ℕ) (C : Facets37161),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A.card + B.card = d + 2 ∧
    (∀ t ∈ C, ¬ A ⊆ t ∧ ¬ B ⊆ t) ∧
    K = C ∪ B.image (fun b => (A ∪ B).erase b) ∧
    L = C ∪ A.image (fun a => (A ∪ B).erase a)

def sphere37161 (d : ℕ) (K : Facets37161) : Prop :=
  ∃ s : Finset ℕ, s.card = d + 2 ∧
    Relation.ReflTransGen (move37161 d) K (s.image fun v => s.erase v)

def closed37161 (d : ℕ) (K : Facets37161) : Prop :=
  K.Nonempty ∧ (∀ t ∈ K, t.card = d + 1) ∧
    ∀ v ∈ K.biUnion id, sphere37161 (d - 1)
      ((K.filter fun t => v ∈ t).image fun t => t.erase v)

def recognize37161 (d : ℕ) (Q : Facets37161 → Prop) : Prop :=
  ∃ p : Code37161 → Prop, ComputablePred p ∧
    ∀ w, closed37161 d (read37161 w) → (p w ↔ Q (read37161 w))

def product37161 (K : Facets37161) : Prop :=
  ∃ f : Fin 4 × Fin 4 → ℕ, Function.Injective f ∧
    K = ((Finset.univ : Finset (Fin 4 × Fin 4)).powerset.filter fun s =>
      s.card = 5 ∧ (s.image Prod.fst).card ≤ 3 ∧ (s.image Prod.snd).card ≤ 3 ∧
      ∀ u ∈ s, ∀ v ∈ s, (u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∨ (v.1 ≤ u.1 ∧ v.2 ≤ u.2)).image
        (fun s => s.image f)

def chain37161 : ℕ → Facets37161 → Prop
  | 0, K => product37161 K
  | n + 1, K => ∃ X Y : Facets37161, chain37161 n X ∧ product37161 Y ∧
      ∃ t ∈ X, t ∈ Y ∧ (X.biUnion id ∩ Y.biUnion id) = t ∧
        K = X.erase t ∪ Y.erase t

def wishpool_target_prop : Prop :=
  ¬ recognize37161 4 (fun K =>
    ∃ L, chain37161 13 L ∧ Relation.ReflTransGen (move37161 4) K L)