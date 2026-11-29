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

/-!
# A necessary condition on the shared prime powers in Erdős problem 1052

Write the exponent of two in a unitary perfect number as 2m, with m odd. Let k
count the factors of m that are 5 or 7 modulo 8, including multiplicities.
Suppose every odd prime power shared by the seed 4^m+1 and the repeated odd
part of n is at most M. Then 1+2k is at most the exponent of three in n plus
the sum of floor(log_p M) over primes p ≤ M with p = 5 modulo 12.

The last theorem, `Aurifeuillean.overlap_capacity`, proves this necessary
condition. The existence of a uniform M for all n remains open.

Checked with Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The definition is from google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The unitary-divisor product lemmas
are reproduced from the reductions by adammcarter and Dugongue in
lefttosolve2/open-math-agents at 6a6e42d652ccd56023be7bb2ca410854fa72a675.
Progren applied the signed factorization for a single prime in another branch.
-/

namespace Erdos1052

def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end Erdos1052

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace Aurifeuillean

/-- A component of the factorization of x² + 1 divides x⁴ − 1. -/
theorem period (x y : Int) (h : y*y = 2*x) :
    x+1+y ∣ x^4-1 := by
  refine ⟨(x+1-y)*(x^2-1), ?_⟩
  grind

private theorem period_pow (x d : Int) (h : d ∣ x^4-1) (k : Nat) :
    d ∣ x^(4*k)-1 := by
  obtain ⟨w, hw⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v*x^4+w, ?_⟩
    rw [Nat.mul_succ, Int.pow_add]
    grind

/-- If the odd multiplier is 5 modulo 8, the two signed components switch. -/
theorem lift_five (x y : Int) (h : y*y = 2*x) (k : Nat) :
    x+1+y ∣ x^(8*k+5)+1-y*x^(4*k+2) := by
  obtain ⟨u,hu⟩ := period_pow x _ (period x y h) k
  obtain ⟨v,hv⟩ := period_pow x _ (period x y h) (2*k)
  rw [show 4*(2*k)=8*k by omega] at hv
  refine ⟨v*x^5-y*u*x^2+(x+1-y)*(x^3+1)-x^2, ?_⟩
  rw [Int.pow_add, Int.pow_add]
  grind

/-- If the odd multiplier is 7 modulo 8, each component keeps its sign. -/
theorem lift_seven (x y : Int) (h : y*y = 2*x) (k : Nat) :
    x+1+y ∣ x^(8*k+7)+1+y*x^(4*k+3) := by
  obtain ⟨u,hu⟩ := period_pow x _ (period x y h) k
  obtain ⟨v,hv⟩ := period_pow x _ (period x y h) (2*k)
  rw [show 4*(2*k)=8*k by omega] at hv
  refine ⟨v*x^7+y*u*x^3+(x+1-y)*(x^2-1)*(x^3-1)+x^3, ?_⟩
  rw [Int.pow_add, Int.pow_add]
  rw [show x^(8*k) = (x+1+y)*v+1 by omega,
      show x^(4*k) = (x+1+y)*u+1 by omega]
  grind only

private theorem even_residue (x : Int) (hx : x % 3 = 2) (k : Nat) :
    x^(2*k) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Int.pow_add, Int.mul_emod, ih]
    have h : x^2 % 3 = 1 := by rw [show x^2=x*x by grind, Int.mul_emod, hx]; decide
    rw [h]; decide

private theorem odd_residue (x : Int) (hx : x % 3 = 2) (k : Nat) :
    x^(2*k+1) % 3 = 2 := by
  rw [Int.pow_succ, Int.mul_emod,even_residue x hx, hx]; decide

private theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem ratio_residue {d n u : Int} (hu : n = d*u)
    (hd : d%3 ≠ 0) (hn : (n+d)%3 = 0) : u%3 = 2 := by
  rw [hu, Int.add_emod, Int.mul_emod] at hn
  have hd' : d%3=1 ∨ d%3=2 := by omega
  rcases hd' with h|h <;> rw [h] at hn <;> omega

/-- Each of the two component quotients contributes a factor congruent to 2 modulo 3. -/
theorem two_quotients (x y : Int) (k : Nat) (hx : x%3=2) (hy : y%3 ≠ 0)
    (hsq : y*y=2*x) (p : Nat) (hp : p=8*k+5 ∨ p=8*k+7) :
    ∃ u v : Int, 0<u ∧ 0<v ∧ u%3=2 ∧ v%3=2 ∧
      (x^p)^2+1=(x^2+1)*u*v := by
  have hs : (-y)*(-y)=2*x := by grind
  have hden (s : Int) (h : s%3≠0) : (x+1+s)%3 ≠ 0 := by omega
  have hneg : (-y)%3 ≠ 0 := by omega
  have finish (X Z : Int) (hsquare : Z*Z=2*X) (hX : X%3=2)
      (hZ : (Z+y)%3=0) (h₁ : x+1+y ∣ X+1+Z) (h₂ : x+1+(-y) ∣ X+1+(-Z)) :
      ∃ u v : Int, 0<u ∧ 0<v ∧ u%3=2 ∧ v%3=2 ∧ X^2+1=(x^2+1)*u*v := by
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    have pos (a z : Int) (hz : z*z=2*a) : 0 < a+1+z ∧ 0 < a+1+(-z) := by
      have h₁ := sq_nonneg (z+1)
      have h₂ := sq_nonneg (z-1)
      grind only
    have smaller := pos x y hsq
    have larger := pos X Z hsquare
    have pu : 0<u := by
      apply Classical.byContradiction
      intro h
      have H := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt smaller.1) (by omega : u≤0)
      omega
    have pv : 0<v := by
      apply Classical.byContradiction
      intro h
      have H := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt smaller.2) (by omega : v≤0)
      omega
    refine ⟨u,v,pu,pv,ratio_residue hu (hden y hy) (by omega),
                ratio_residue hv (hden (-y) hneg) (by omega),?_⟩
    calc
      X^2+1 = (X+1+Z)*(X+1+(-Z)) := by grind
      _ = ((x+1+y)*(x+1+(-y)))*u*v := by rw [hu,hv]; grind only
      _ = (x^2+1)*u*v := by rw [show (x+1+y)*(x+1+(-y))=x^2+1 by grind only]
  rcases hp with rfl|rfl
  · let t := x^(4*k+2)
    have ht : t%3=1 := by simpa [t, show 4*k+2=2*(2*k+1) by omega] using even_residue x hx (2*k+1)
    have hX : x^(8*k+5)%3=2 := by simpa only [show 2*(4*k+2)+1=8*k+5 by omega] using odd_residue x hx (4*k+2)
    have hpow : x^(8*k+5)=t*t*x := by rw [show 8*k+5=(4*k+2)+(4*k+2)+1 by omega, Int.pow_succ, Int.pow_add]
    refine finish _ (-(y*t)) (by rw [hpow]; grind only) hX ?_ ?_ ?_
    · have h' := Int.mul_emod y t 3
      rw [ht] at h'
      omega
    · simpa [Int.sub_eq_add_neg,t] using lift_five x y hsq k
    · have hh := lift_five x (-y) hs k
      simpa [Int.sub_eq_add_neg,t,Int.neg_mul] using hh
  · let t := x^(4*k+3)
    have ht : t%3=2 := by simpa only [t,show 2*(2*k+1)+1=4*k+3 by omega] using odd_residue x hx (2*k+1)
    have hX : x^(8*k+7)%3=2 := by simpa only [show 2*(4*k+3)+1=8*k+7 by omega] using odd_residue x hx (4*k+3)
    have hpow : x^(8*k+7)=t*t*x := by rw [show 8*k+7=(4*k+3)+(4*k+3)+1 by omega, Int.pow_succ, Int.pow_add]
    refine finish _ (y*t) (by rw [hpow]; grind only) hX ?_ ?_ ?_
    · have h' := Int.mul_emod y t 3
      rw [ht] at h'
      omega
    · exact lift_seven x y hsq k
    · simpa [t,Int.neg_mul] using lift_seven x (-y) hs k

end Aurifeuillean

namespace Aurifeuillean

theorem weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (((a*b):ℕ).primeFactorsList.filter (fun q => q%3==2)).length = (a.primeFactorsList.filter (fun q => q%3==2)).length + (b.primeFactorsList.filter (fun q => q%3==2)).length := by
  have h := (Nat.perm_primeFactorsList_mul ha hb).filter (fun q => q%3 == 2)
  simpa using h.length_eq

private theorem weight_pos {n : ℕ} (h : n%3=2) : 0 < (n.primeFactorsList.filter (fun q => q%3==2)).length := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => contradiction
  | prime q hq => simp [Nat.primeFactorsList_prime hq,h]
  | mul a b ia ib =>
    rw [weight_mul (by rintro rfl; simp at h) (by rintro rfl; simp at h)]
    rw [Nat.mul_mod] at h
    have a3 := Nat.mod_lt a (by decide : 0<3)
    have b3 := Nat.mod_lt b (by decide : 0<3)
    have d : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with h₁|h₁ <;> rcases b01 with h₂|h₂ <;> simp [h₁,h₂] at h
    rcases d with h₁|h₂
    · have := ia h₁; omega
    · have := ib h₂; omega

private theorem weight_mono {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) :
    (a.primeFactorsList.filter (fun q => q%3==2)).length ≤ (b.primeFactorsList.filter (fun q => q%3==2)).length := by
  obtain ⟨c,rfl⟩ := hd
  rw [weight_mul (by aesop) (by aesop)]
  omega

/-- A prime multiplier in either residue class adds two units of weight to the seed. -/
theorem seed_increment (b p : ℕ) (hb : b%2=1) (hp : p%8=5 ∨ p%8=7) :
    (((4^b+1):ℕ).primeFactorsList.filter (fun q => q%3==2)).length + 2 ≤ (((4^(b*p)+1):ℕ).primeFactorsList.filter (fun q => q%3==2)).length := by
  let x := (2:ℤ)^b
  let y := (2:ℤ)^((b+1)/2)
  have hx : x%3=2 := by
    simpa only [x,show 2*(b/2)+1=b by omega] using odd_residue 2 (by decide) (b/2)
  have hy : y%3≠0 := by
    intro h
    have hy' : (3:ℤ) ∣ y := Int.dvd_iff_emod_eq_zero.mpr h
    exact (by decide : ¬(3:ℤ) ∣ 2) ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow hy')
  have hs : y*y=2*x := by
    dsimp [x,y]
    rw [←pow_add,show (b+1)/2+(b+1)/2=b+1 by omega, pow_succ]
    ring
  obtain ⟨u,v,hu,hv,hU,hV,he⟩ := two_quotients x y (p/8) hx hy hs p (by omega)
  lift u to ℕ using (le_of_lt hu)
  lift v to ℕ using (le_of_lt hv)
  have scale (t : ℕ) : ((2:ℤ)^t)^2=4^t := by rw [←pow_mul, mul_comm t, pow_mul]; norm_num
  rw [show x^p=(2:ℤ)^(b*p) by simp [x,pow_mul],scale,show x^2=(4:ℤ)^b from scale b] at he
  have E : (4:ℕ)^(b*p)+1=(4^b+1)*u*v := by exact_mod_cast he
  have hu' : 0<u := by exact_mod_cast hu
  have hv' : 0<v := by exact_mod_cast hv
  have hU' : u%3=2 := by exact_mod_cast hU
  have hV' : v%3=2 := by exact_mod_cast hV
  rw [E,weight_mul (by positivity) hv'.ne',weight_mul (by positivity) hu'.ne']
  have := weight_pos hU'
  have := weight_pos hV'
  omega

/-- The bound counts repeated prime divisors separately. -/
theorem seed_weight (m : ℕ) (hm : m%2=1) :
    1 + 2*(m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ (((4^m+1):ℕ).primeFactorsList.filter (fun q => q%3==2)).length := by
  suffices H : ∀ L : List ℕ, L.prod%2=1 →
      1+2*(L.filter (fun p => p%8==5 || p%8==7)).length ≤ (((4^L.prod+1):ℕ).primeFactorsList.filter (fun q => q%3==2)).length by
    simpa only [Nat.prod_primeFactorsList (show m≠0 by omega)] using H m.primeFactorsList
      (by simpa only [Nat.prod_primeFactorsList (show m≠0 by omega)] using hm)
  intro L
  induction L with
  | nil =>
    intro _
    exact weight_pos (n:=5) (by decide)
  | cons p L ih =>
    intro h
    rw [List.prod_cons,Nat.mul_mod] at h
    have ph : p%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h'|h' <;> simp_all
    have lh : L.prod%2=1 := by simpa [ph] using h
    have old := ih lh
    rw [List.prod_cons,Nat.mul_comm p]
    by_cases classes : p%8=5 ∨ p%8=7
    · have inc := seed_increment L.prod p lh classes
      have test : (p%8==5 || p%8==7)=true := by simpa using classes
      simp only [List.filter_cons_of_pos, test, List.length_cons]
      omega
    · have od : Odd p := ⟨p/2,by omega⟩
      have d : 4^L.prod+1 ∣ 4^(L.prod*p)+1 := by
        simpa only [pow_mul, one_pow] using od.nat_add_dvd_pow_add_pow (4^L.prod) 1
      have test : (p%8==5 || p%8==7)=false := by simpa using classes
      simpa [List.filter_cons,test] using old.trans (weight_mono (by positivity) d)

end Aurifeuillean


namespace Aurifeuillean

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- The maximum number of occurrences available from odd prime powers at most M
whose prime is 5 modulo 12. Each exponent is counted up to its natural logarithmic bound. -/
def repeatedCapacity (M : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (M+1)).filter (fun p => p.Prime ∧ p%12=5), Nat.log p M

/-- A uniform upper bound on the repeated prime powers shared with the seed
forces a restriction on the prime factors of half the even exponent. -/
theorem overlap_capacity {n m M : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (exp : n.factorization 2 = 2*m) (odd : m%2=1)
    (bound : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 → p ∣ 4^m+1 →
      p ^ min (n.factorization p) ((4^m+1 : ℕ).factorization p) ≤ M) :
    1 + 2*(m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤
      n.factorization 3 + repeatedCapacity M := by
  classical
  let s := 4^m+1
  let L := s.primeFactorsList.filter (fun q => q%3==2)
  let Q := L.toFinset
  let simple := Q.filter (fun q => n.factorization q = 1)
  let repeated := Q.filter (fun q => ¬ n.factorization q = 1)
  let candidates := (Finset.range (M+1)).filter (fun p => p.Prime ∧ p%12=5)
  have hn := perfect.2.ne'
  have hs : s ≠ 0 := Nat.succ_ne_zero _
  have ht : 2*n ≠ 0 := mul_ne_zero (by decide) hn
  have eqseed : 1+2^n.factorization 2 = s := by dsimp [s]; rw [exp,pow_mul]; norm_num [Nat.add_comm]
  have sd : s ∣ 2*n := by
    rw [← prod_eq_two_mul perfect, ← eqseed]
    exact Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect perfect,hn⟩)
  have sodd : ¬2∣s := by
    have h : 2∣4^m := (by decide : 2∣4).trans (dvd_pow_self 4 (by omega : m≠0))
    dsimp [s]; omega
  have spec {q : ℕ} (hq : q∈Q) :
      q.Prime ∧ q ∣ s ∧ q%3=2 ∧ q≠2 ∧ q∈n.primeFactors ∧ s.factorization q ≤ n.factorization q := by
    obtain ⟨hqf,hres⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hp := Nat.prime_of_mem_primeFactorsList hqf
    have hd := Nat.dvd_of_mem_primeFactorsList hqf
    have h2 : q ≠ 2 := by rintro rfl; exact sodd hd
    have he := (Nat.factorization_le_iff_dvd hs ht).2 sd q
    have fact2 : (2:ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn,Finsupp.add_apply,fact2,zero_add] at he
    exact ⟨hp,hd,by simpa using hres,h2,Nat.mem_primeFactors.mpr ⟨hp,
      (hp.dvd_mul.mp (hd.trans sd)).resolve_left (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),hn⟩,he⟩
  have count {q : ℕ} (hq : q∈Q) : L.count q = s.factorization q := by
    have hr := (spec hq).2.2.1
    simp [L,List.count_filter,hr,Nat.primeFactorsList_count_eq]
  have simple_count : (∑ q ∈ simple,L.count q) ≤ simple.card := by
    calc
      _ ≤ ∑ _q ∈ simple, 1 := Finset.sum_le_sum fun q hq => by
        obtain ⟨hQ,hsim⟩ := Finset.mem_filter.mp hq
        rw [count hQ]; exact (spec hQ).2.2.2.2.2.trans hsim.le
      _ = _ := by simp
  have three_dvd : 3^simple.card ∣ 2*n := by
    rw [← prod_eq_two_mul perfect, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 3) (fun q => 1+q^n.factorization q) ?_).trans
      (Finset.prod_dvd_prod_of_subset simple n.primeFactors _ ?_)
    · intro q hq
      obtain ⟨hQ,hsim⟩ := Finset.mem_filter.mp hq
      have hr := (spec hQ).2.2.1
      rw [hsim,pow_one]; omega
    · intro q hq; exact (spec (Finset.mem_filter.mp hq).1).2.2.2.2.1
  have simple_lim := (Nat.prime_three.pow_dvd_iff_le_factorization ht).mp three_dvd
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn,Finsupp.add_apply] at simple_lim
  have f23 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [f23, zero_add] at simple_lim
  have repeated_bounds {q : ℕ} (hq : q∈repeated) : q∈candidates ∧ L.count q ≤ Nat.log q M := by
    obtain ⟨hQ,hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hd,hmod,h2,hnq,he⟩ := spec hQ
    have hb := bound q hnq h2 hr hd
    change q ^ min (n.factorization q) (s.factorization q) ≤ M at hb
    rw [min_eq_right he] at hb
    have pos := hp.factorization_pos_of_dvd hs hd
    have : Fact q.Prime := ⟨hp⟩
    have zero : ((4^m+1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at zero
    have square : ((2 : ZMod q)^m)^2 = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      convert zero using 1
      norm_num
    have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
    have parity := hp.eq_two_or_odd.resolve_left h2
    have mod12 : q%12=5 := by omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Nat.le_self_pow pos.ne' q).trans hb; omega),hp,mod12⟩,
      (count hQ) ▸ Nat.le_log_of_pow_le hp.one_lt hb⟩
  have rep_lim : (∑ q ∈ repeated,L.count q) ≤ repeatedCapacity M :=
    (Finset.sum_le_sum fun _ hq => (repeated_bounds hq).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hq => (repeated_bounds hq).1) (by intros; omega))
  have split : (∑ q ∈ simple,L.count q) + (∑ q ∈ repeated,L.count q) = L.length :=
    (Finset.sum_filter_add_sum_filter_not Q _ _).trans (List.sum_toFinset_count_eq_length L)
  have lower := seed_weight m odd
  change 1+2*_ ≤ L.length at lower
  omega

/-- At M = 5, only one occurrence of the prime 5 is available from the repeated
part. All remaining forced occurrences must be paid for by factors of three. -/
theorem overlap_five {n m : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (exp : n.factorization 2 = 2*m) (odd : m%2=1)
    (bound : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 → p ∣ 4^m+1 →
      p ^ min (n.factorization p) ((4^m+1 : ℕ).factorization p) ≤ 5) :
    2*(m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤
      n.factorization 3 := by
  have h := overlap_capacity perfect exp odd bound
  have cap : repeatedCapacity 5 = 1 := by decide
  omega

end Aurifeuillean

#print axioms Aurifeuillean.overlap_five
#print axioms Aurifeuillean.overlap_capacity
