import Mathlib.GroupTheory.Perm.Support

namespace SimultaneousConjugacy
open Equiv Equiv.Perm

/-- Swapping two input columns of a nonidentity permutation can strictly
decrease the number of moved points. This supplies a descending edge
from every nonroot tuple in the reverse-search enumeration. -/
theorem descending_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) (hx : p x ≠ x) :
    ((p * swap x (p x)).support).card < p.support.card := by
  have h₁ : x ∈ p.support := mem_support.mpr hx
  have h₂ : p x ∈ p.support := apply_mem_support.mpr h₁
  have sub : (p * swap x (p x)).support ⊆ p.support := by
    intro z hz
    by_contra h
    have hzx : z ≠ x := fun e => h (e ▸ h₁)
    have hzy : z ≠ p x := fun e => h (e ▸ h₂)
    have fixed : p z = z := by simpa [mem_support] using h
    exact (mem_support.mp hz) (by simp [mul_apply, swap_apply_of_ne_of_ne hzx hzy, fixed])
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨sub, fun e => ?_⟩
  have hm : p x ∈ (p * swap x (p x)).support := e.symm ▸ h₂
  exact (mem_support.mp hm) (by simp [mul_apply])
end SimultaneousConjugacy
#print axioms SimultaneousConjugacy.descending_swap
