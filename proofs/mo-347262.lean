import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Range

/-!
# Output size for the irreducibles of a one-equation monoid
Source: https://mathoverflow.net/questions/347262
Credit: @kieranhiett-maker

For the integer row (1,1,-M), balanced nonnegative triples satisfy
a+b=M*c. An atom is nonzero and admits no decomposition into two
nonzero balanced triples. The exact atom count rules out a total running
time polynomial in the binary input length for explicit enumeration.
-/
namespace OMA.S_mo_347262
abbrev Triple := ℕ × ℕ × ℕ

def Balanced (M : ℕ) (x : Triple) : Prop := x.1 + x.2.1 = M * x.2.2

def Atom (M : ℕ) (x : Triple) : Prop :=
  Balanced M x ∧ x ≠ 0 ∧ ∀ u v : Triple,
    Balanced M u → Balanced M v → u + v = x → u = 0 ∨ v = 0

def generators (M : ℕ) : Finset Triple :=
  (Finset.range (M+1)).image (fun i => (i,M-i,1))

private theorem last_zero {M : ℕ} (x : Triple) (h : Balanced M x)
    (hz : x.2.2 = 0) : x = 0 := by
  rcases x with ⟨a,b,c⟩
  change c = 0 at hz
  change a+b = M*c at h
  subst c
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

private theorem iff_one {M : ℕ} (x : Triple) :
    Atom M x ↔ Balanced M x ∧ x.2.2 = 1 := by
  constructor
  · rintro ⟨hb,hn,irr⟩
    refine ⟨hb, ?_⟩
    rcases x with ⟨a,b,c⟩
    change c = 1
    cases c with
    | zero => exact (hn (last_zero _ hb rfl)).elim
    | succ c =>
      by_contra contra
      change a+b = M*(c+1) at hb
      rw [Nat.mul_succ] at hb
      let i := min M a
      have hi : i ≤ M := min_le_left _ _
      have ha : i ≤ a := min_le_right _ _
      have hh : M-i ≤ b := by dsimp [i]; omega
      let u : Triple := (i,M-i,1)
      let v : Triple := (a-i,b-(M-i),c)
      have hu : Balanced M u := by change i+(M-i) = M*1; omega
      have hv : Balanced M v := by change a-i+(b-(M-i)) = M*c; omega
      have hs : u+v = (a,b,c+1) := by
        change (i+(a-i),(M-i)+(b-(M-i)),1+c) = _
        congr 1 <;> try omega
        congr 1 <;> omega
      rcases irr u v hu hv hs with h|h
      · have h' := congrArg (fun z : Triple => z.2.2) h
        change 1 = 0 at h'
        omega
      · have h' := congrArg (fun z : Triple => z.2.2) h
        change c = 0 at h'
        omega
  · rintro ⟨h,one⟩
    refine ⟨h, ?_, ?_⟩
    · rintro rfl
      exact Nat.zero_ne_one one
    · intro u v hu hv sum
      have z := congrArg (fun t : Triple => t.2.2) sum
      change u.2.2 + v.2.2 = x.2.2 at z
      rcases (show u.2.2 = 0 ∨ v.2.2 = 0 by omega) with h|h
      · exact Or.inl (last_zero _ hu h)
      · exact Or.inr (last_zero _ hv h)

theorem main : ∀ M : ℕ,
    (∀ x : Triple, Atom M x ↔ x ∈ generators M) ∧
    (generators M).card = M+1 := by
  intro M
  constructor
  · rintro ⟨a,b,c⟩
    rw [iff_one]
    simp only [generators,Finset.mem_image,Finset.mem_range]
    change (a+b=M*c ∧ c=1) ↔ _
    constructor
    · rintro ⟨h,rfl⟩
      refine ⟨a, by omega, ?_⟩
      have : M-a=b := by omega
      simp [this]
    · rintro ⟨i,hi,h⟩
      cases h
      exact ⟨by omega,rfl⟩
  · rw [generators,Finset.card_image_of_injective _ (by
      intro i j h
      exact congrArg Prod.fst h),Finset.card_range]

end OMA.S_mo_347262

#print axioms OMA.S_mo_347262.main
