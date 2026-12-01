import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4504

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 13, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))

def coeff : (Fin 4 → Bool) → ZMod 4 := fun p =>
  if p = ![false, true, true, false] then 1
  else if p = ![true, false, true, false] then 1
  else if p = ![true, true, false, false] then 1
  else if p = ![true, true, true, false] then 2
  else 0

theorem zero_mem_hull : (fun _ : Fin 4 => false) ∈ hull 4 rel := by
  unfold hull InHull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨coeff, ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

theorem zero_not_mem_rel : (fun _ : Fin 4 => false) ∉ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

theorem refute : ¬ (rel = hull 4 rel) := by
  intro h
  have hx : (fun _ : Fin 4 => false) ∈ rel := by
    rw [h]
    exact zero_mem_hull
  exact zero_not_mem_rel hx

end PEqualNP.Outside.L_lib_4504

theorem PEqualNP.Outside.L_lib_4504 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 13, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  exact PEqualNP.Outside.L_lib_4504.refute
