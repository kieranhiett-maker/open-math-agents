import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-- An odd number below 5057 supported on the three surviving odd primes is
one or a single prime. Two such prime factors would already exceed the cutoff. -/
lemma odd_part_options {w : ℕ} (pos : 0<w) (small : w<5057)
    (support : ∀ r, r.Prime → r ∣ w → r=223 ∨ r=607 ∨ r=3967) :
    w=1 ∨ w=223 ∨ w=607 ∨ w=3967 := by
  by_cases one : w=1
  · exact Or.inl one
  let r := w.minFac
  have hr : r.Prime := Nat.minFac_prime one
  have hd : r ∣ w := Nat.minFac_dvd _
  obtain ⟨z,hz⟩ := hd
  have hrlist := support r hr ⟨z,hz⟩
  by_cases z1 : z=1
  · simpa [hz,z1] using Or.inr (a := w=1) hrlist
  have hzp := Nat.minFac_prime z1
  have hzd := Nat.minFac_dvd z
  have hzlist := support z.minFac hzp (hzd.trans (hz ▸ dvd_mul_left _ _))
  have zpos : 0<z := Nat.pos_of_ne_zero (fun z0 => by rw [z0,mul_zero] at hz; omega)
  have zl := Nat.le_of_dvd zpos hzd
  have rlo : 223≤r := by rcases hrlist with h|h|h <;> omega
  have zlo : 223≤z := by rcases hzlist with h|h|h <;> omega
  nlinarith [Nat.mul_le_mul rlo zlo]

set_option maxRecDepth 5000 in
/-- All surviving products 2*7933*2^e*w below the cutoff. -/
lemma donor_table (e w q : ℕ) (he : e≤12) (hw : w=1 ∨ w=223 ∨ w=607 ∨ w=3967)
    (small : 2^e*w<5057) (eq : q+1=15866*(2^e*w)) (pr : q.Prime) :
    q=63463 ∨ q=1015423 ∨ q=9630661 := by
  let factors : List (List ℕ) := [[5, 3, 0, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5],
    [11, 3, 991, 3, 43, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 509, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  have table : ∀ i : Fin 13, ∀ v : Fin 4,
      let u := [1,223,607,3967][v.val]!
      let m := 2^i.val*u
      let x := 15866*m-1
      let f := (factors[v.val]!)[i.val]!
      m<5057 → x=63463 ∨ x=1015423 ∨ x=9630661 ∨ (1<f ∧ f<x ∧ f∣x) := by decide
  have useRow (v : Fin 4) (row : [1,223,607,3967][v.val]! = w) :
      q=63463 ∨ q=1015423 ∨ q=9630661 := by
    have checked := table ⟨e,by omega⟩ v
    dsimp only at checked
    rw [row] at checked
    have hq : 15866*(2^e*w)-1=q := by omega
    rw [hq] at checked
    rcases checked small with h|h|h|⟨gt,lt,dvd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rcases (Nat.dvd_prime pr).mp dvd with one|eq <;> omega
  rcases hw with rfl|rfl|rfl|rfl
  · exact useRow 0 rfl
  · exact useRow 1 rfl
  · exact useRow 2 rfl
  · exact useRow 3 rfl


#print axioms donor_table
