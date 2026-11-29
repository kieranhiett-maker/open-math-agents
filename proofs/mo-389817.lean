import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Counting Reed–Muller evaluations with no consecutive ones
Source: https://mathoverflow.net/questions/389817
The ordering is any Gray path, with no edge from the last word back to the first.
The proposed exact answer uses inclusion–exclusion and binary matrix ranks.
-/
namespace OMA.S_mo_389817

abbrev Point (m : ℕ) := Fin m → ZMod 2
abbrev Monomial (m r : ℕ) := {s : Finset (Fin m) // s.card ≤ r}

def column {m r : ℕ} (x : Point m) (s : Monomial m r) : ZMod 2 :=
  ∏ j ∈ s.val, x j

def word {m r : ℕ} (order : Fin (2^m) ≃ Point m)
    (a : Monomial m r → ZMod 2) (i : Fin (2^m)) : ZMod 2 :=
  ∑ s, a s * column (order i) s

def gray {m : ℕ} (order : Fin (2^m) ≃ Point m) : Prop :=
  ∀ i j, i.val + 1 = j.val →
    (Finset.univ.filter (fun k => order i k ≠ order j k)).card = 1

abbrev Edge (m : ℕ) := {i : Fin (2^m) // i.val + 1 < 2^m}

def rightEnd {m : ℕ} (e : Edge m) : Fin (2^m) := ⟨e.val.val+1,e.property⟩

noncomputable def code {m : ℕ} (r : ℕ) (order : Fin (2^m) ≃ Point m) :=
  Finset.univ.image (word (r:=r) order)

noncomputable def endpointRank {m : ℕ} (r : ℕ) (order : Fin (2^m) ≃ Point m)
    (edges : Finset (Edge m)) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    ((fun i => column (r:=r) (order i)) '' ((↑(edges.image Subtype.val ∪ edges.image rightEnd)) : Set (Fin (2^m)))))

open Finset
private theorem word_injective {m r : ℕ} (o : Fin (2^m) ≃ Point m) :
    Function.Injective (word (r:=r) o) := by
  classical
  intro a b hab
  funext t
  suffices H : ∀ k, ∀ t : Monomial m r, t.val.card = k → a t = b t by exact H _ t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht
    let x : Point m := fun j => if j ∈ t.val then 1 else 0
    have ev := congrFun hab (o.symm x)
    change (∑ s, a s * column (o (o.symm x)) s) = ∑ s, b s * column (o (o.symm x)) s at ev
    rw [o.apply_symm_apply] at ev
    have ct : column x t = 1 := by simp [column,x]
    have rest : ∀ s ∈ (univ.erase t), a s * column x s = b s * column x s := by
      intro s hs
      by_cases sub : s.val ⊆ t.val
      · have ne : s.val ≠ t.val := fun eq => (ne_of_mem_erase hs) (Subtype.ext eq)
        rw [ih s.val.card (ht ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)) s rfl]
      · obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp sub
        have z : column x s = 0 := Finset.prod_eq_zero hj (by simp [x,hn])
        simp [z]
    rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ (fun s => b s * column x s) (mem_univ t),
      ct,mul_one,mul_one,Finset.sum_congr rfl rest] at ev
    exact add_right_cancel ev

private theorem fiber_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ (ZMod 2)) (z : κ → ZMod 2) :
    Nat.card {v : κ → ZMod 2 // A.mulVecLin v = A.mulVecLin z} =
      2^(Fintype.card κ - A.rank) := by
  classical
  let f := A.mulVecLin
  let shift : {v // f v = f z} ≃ LinearMap.ker f :=
    { toFun := fun v => ⟨v.val-z, by simp [LinearMap.mem_ker,v.property]⟩
      invFun := fun v => ⟨v.val+z,by simp [map_add,LinearMap.mem_ker.mp v.property]⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr shift, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi] at h
  change A.rank + Module.finrank (ZMod 2) (LinearMap.ker f) = _ at h
  rw [ZMod.card,show Fintype.card κ - A.rank = Module.finrank (ZMod 2) (LinearMap.ker f) by omega]

private theorem mem_fold {α ι : Type*} [Fintype α] [DecidableEq α] (a : α) (s : Finset ι) (B : ι → Finset α) : a ∈ s.inf B ↔ ∀ i ∈ s, a ∈ B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.inf_insert,Finset.inf_eq_inter,ih]

private theorem intersection_count {m r : ℕ} (o : Fin (2^m) ≃ Point m) (t : Finset (Edge m)) :
    (t.inf (fun e => univ.filter (fun a : Monomial m r → ZMod 2 =>
      word o a e.val = 1 ∧ word o a (rightEnd e) = 1))).card =
    2^(Fintype.card (Monomial m r) - endpointRank r o t) := by
  classical
  let E := t.image Subtype.val ∪ t.image rightEnd
  let A : Matrix E (Monomial m r) (ZMod 2) := fun i s => column (o i.val) s
  let empty : Monomial m r := ⟨∅,by simp⟩
  let z : Monomial m r → ZMod 2 := fun s => if s=empty then 1 else 0
  have evalA (a : Monomial m r → ZMod 2) (i : E) : A.mulVecLin a i = word o a i.val := by
    change (∑ s, column (o i.val) s * a s) = _
    simp only [word,mul_comm]
  have constant (i : E) : A.mulVecLin z i=1 := by simp [evalA,word,z,empty,column,ite_mul]
  let B (e : Edge m) := univ.filter (fun a : Monomial m r → ZMod 2 =>
    word o a e.val=1 ∧ word o a (rightEnd e)=1)
  have membership (a : Monomial m r → ZMod 2) : a ∈ t.inf B ↔ A.mulVecLin a = A.mulVecLin z := by
    have expand : a ∈ t.inf B ↔ ∀ e ∈ t, word o a e.val=1 ∧ word o a (rightEnd e)=1 := by
      simp only [mem_fold,B,mem_filter,mem_univ,true_and]
    rw [expand]
    constructor
    · intro h
      funext i
      rw [constant,evalA]
      rcases mem_union.mp i.property with left|right
      · obtain ⟨e,he,hv⟩ := mem_image.mp left
        rw [←hv];exact (h e he).1
      · obtain ⟨e,he,hv⟩ := mem_image.mp right
        rw [←hv];exact (h e he).2
    · intro h e he
      have both (i : E) := (evalA a i).symm.trans ((congrFun h i).trans (constant i))
      exact ⟨both ⟨_,mem_union_left _ (mem_image_of_mem _ he)⟩,
        both ⟨_,mem_union_right _ (mem_image_of_mem _ he)⟩⟩
  have rankEq : A.rank = endpointRank r o t := by
    rw [Matrix.rank_eq_finrank_span_row]
    have eq : Set.range A.row = (fun i => column (r:=r) (o i)) '' (E : Set (Fin (2^m))) := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    rw [eq];rfl
  have equiv := Equiv.subtypeEquivRight membership
  change (t.inf B).card = _
  calc
    _ = Nat.card {a // a ∈ t.inf B} := by simp
    _ = _ := Nat.card_congr equiv
    _ = _ := by rw [fiber_count A z,rankEq]

theorem main : ∀ (m r : ℕ) (order : Fin (2^m) ≃ Point m), gray order →
    (((code r order).filter (fun w => ∀ e : Edge m,
      ¬ (w e.val = 1 ∧ w (rightEnd e) = 1))).card : ℤ) =
    ∑ edges : Finset (Edge m), (-1 : ℤ)^edges.card *
      2^(Fintype.card (Monomial m r) - endpointRank r order edges) := by
  classical
  intro m r o _
  let B (e : Edge m) := univ.filter (fun a : Monomial m r → ZMod 2 =>
    word o a e.val = 1 ∧ word o a (rightEnd e) = 1)
  let good := (univ : Finset (Edge m)).inf fun e => (B e)ᶜ
  have imageEq : (code r o).filter (fun w => ∀ e : Edge m,
      ¬ (w e.val = 1 ∧ w (rightEnd e) = 1)) = good.image (word (r:=r) o) := by
    ext w
    simp only [code,mem_filter,mem_image,mem_univ,true_and,good,mem_fold,mem_compl,B]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨a,fun e _ => h e,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,rfl⟩,fun e => h e trivial⟩
  rw [imageEq,card_image_of_injective _ (word_injective o)]
  have ie := inclusion_exclusion_card_inf_compl (univ : Finset (Edge m)) B
  simpa [good,B,intersection_count] using ie

#print axioms main
end OMA.S_mo_389817
