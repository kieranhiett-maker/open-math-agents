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
# A restriction on the even exponent in Erdős problem 1052

When 3 is the only repeated odd prime of a unitary perfect n, its exponent is 11,
and the exponent of 2 is twice an odd m, at most three prime factors of m,
counting repetitions, can be 5 or 7 modulo 8.

The theorem `unitary_count` near the end states this result directly. The theorem
`main` splits the assigned uniform-bound problem into two remaining cases.
It does not prove either remaining bound.

The project subsequently merged `OMA.E1052.Eleven.excludes_two_mod_four`,
which excludes the entire exponent-11 case considered here when the exponent
of 2 is twice an odd integer. The separate arithmetic bound
`Aurifeuillean.seed_weight` below holds for every positive odd integer m.

This standalone file is for use with Lean 4.33.1 and mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. The upstream definition is from
google-deepmind/formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The existing balance and divisibility lemmas used below are reproduced from
lefttosolve2/open-math-agents at 6a6e42d652ccd56023be7bb2ca410854fa72a675.
The upstream reductions are credited to adammcarter and Dugongue.
Progren used the signed factorization for a single prime in a different case.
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

theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith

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

theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h
theorem three_not_dvd_rhs {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) :
    ¬ 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3P
    exact h3P hp
theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 11 ∨ n.factorization 3 = 13 ∨ n.factorization 3 = 19) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 11 → ∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 13 → ∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 19 → ∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1


-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @kieranhiett-maker

-- For e = 11 and a = 2m with m odd, every prime multiplier 5 or 7 modulo 8
-- adds two distinct factors 2 modulo 3 to the squarefree seed 4^m + 1.
-- The exponent-eleven balance leaves room for at most three such multipliers,
-- including repetitions. H1 records this restriction. H2 treats the other residues of a.
-- The signed factorization extends Progren's one-prime argument for the 5^2 branch.
-- The balance uses adammcarter's and Dugongue's earlier reductions.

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

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxRecDepth 4096 in
/-- In the exponent-eleven balance with a = 2m and m odd, at most three prime
factors of m, counted with multiplicity, may lie in the classes 5, 7 modulo 8. -/
theorem balance_count (m : ℕ) (hm : m%2=1) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3P : 3∉P)
    (E : (2^(2*m)+1)*(1+3^11)*∏ p∈P,(p+1) =
      2^(2*m+1)*3^11*∏ p∈P,p) :
    (m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ 3 := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have hnz {c : ℕ} (hc : c≠3) : c ∉ ({3} : Finset ℕ) := by simpa using hc
  obtain ⟨step,mem,_,uniqueSource,noSquare,_,source,_⟩ := facts hP hK E
  have p67 := source 67 (by decide) (by decide) (by decide) (by decide)
  have p661 := source 661 (by decide) (by decide) (by decide) (by decide)
  have p331 := step 331 (by decide) (by decide) (by decide) 661 p661 (by decide)
  have p17 := step 17 (by decide) (by decide) (by decide) 67 p67 (by decide)
  have p83 := step 83 (by decide) (by decide) (by decide) 331 p331 (by decide)
  let N := 4^m+1
  have seed : 2^(2*m)+1=N := by dsimp [N]; rw [pow_mul]; norm_num
  have nod2 : ¬ 2∣N := by
    have h : 2∣4^m := (by decide : 2∣4).trans (dvd_pow_self 4 (by omega : m≠0))
    dsimp [N]; omega
  have nod3 : ¬ 3∣N := by
    have h : 4^m%3=1 := by rw [Nat.pow_mod]; norm_num
    dsimp [N]; omega
  have sf : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun q hq hd => by
    have d := (dvd_mul_right q q).trans hd
    have h2 : q≠2 := by rintro rfl; exact nod2 d
    have h3 : q≠3 := by rintro rfl; exact nod3 d
    exact noSquare q hq h2 (hnz h3) (seed ▸ hd)
  let L := N.primeFactorsList.filter (fun q => q%3==2)
  let Q := L.toFinset
  have hcard : Q.card=(N.primeFactorsList.filter (fun q => q%3==2)).length := List.toFinset_card_of_nodup (sf.nodup_primeFactorsList.filter _)
  have spec {q : ℕ} (hq : q∈Q) : q.Prime ∧ q∣N ∧ q%3=2 := by
    obtain ⟨hpf,hmod⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact ⟨Nat.prime_of_mem_primeFactorsList hpf,Nat.dvd_of_mem_primeFactorsList hpf, by simpa using hmod⟩
  have sub : Q ⊆ P := by
    intro q hq
    obtain ⟨hprime,hd,hr⟩ := spec hq
    exact mem q hprime (by rintro rfl; exact nod2 hd) (hnz (by omega)) (seed ▸ hd)
  have disj : Disjoint Q ({17,83} : Finset ℕ) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hpair
    have hd : q∣2^(2*m)+1 := seed ▸ (spec hq).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl|rfl
    · exact uniqueSource 17 (by decide) (by decide) (by decide) hd 67 p67 (by decide)
    · exact uniqueSource 83 (by decide) (by decide) (by decide) hd 331 p331 (by decide)
  have divQ : 3^Q.card ∣ ∏ q∈Q,(q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by have := (spec hq).2.2; omega)
  have divR : 3^3 ∣ ∏ q∈({17,83} : Finset ℕ),(q+1) := by decide
  have subR : ({17,83} : Finset ℕ) ⊆ P := by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro p17 p83
  have lim : Q.card+3 ≤ 11 := by
    by_contra! hh
    apply budget_kernel3 hP h3P E (Finset.union_subset sub subR)
    rw [Finset.prod_union disj]
    have h := mul_dvd_mul divQ divR
    rw [←pow_add] at h
    exact ((pow_dvd_pow 3 (by omega : 11+1 ≤ Q.card+3)).trans h).mul_left _
  have hw := seed_weight m hm
  change 1+2*_ ≤ (N.primeFactorsList.filter (fun q => q%3==2)).length at hw
  omega

end Aurifeuillean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

theorem unitary_count (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (ha : padicValNat 2 n % 4=2) :
    (((padicValNat 2 n / 2).primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ 3) := by
  have hn0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p=1 := by
    intro p hp h2 h3
    have pp := Nat.prime_of_mem_primeFactors hp
    have lo := pp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hi : ¬ 2 ≤ n.factorization p := fun v => h3 ((hr p).mp
      ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn0).mpr v⟩)
    omega
  have h3n : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn h3n (by decide) hs
  have htwo : n.factorization 2 = 2*(padicValNat 2 n/2) := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  rw [he,htwo] at E
  exact Aurifeuillean.balance_count _ (by omega) _ hP (by simp) E

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    (((padicValNat 2 n / 2).primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ 3) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 11 ∨ n.factorization 3 = 13 ∨ n.factorization 3 = 19) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 11 → ∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 13 → ∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 19 → ∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 4 ≠ 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hr he hc h11 h13 h19
  by_cases h : padicValNat 2 n % 4 = 2
  · have e : n.factorization 3 = 11 := by
      rcases he with h'|h'|h'
      · exact h'
      · exact False.elim (h13 h' 2 (by decide) h)
      · exact False.elim (h19 h' 2 (by decide) h)
    exact (hA n hn hr e hc (h11 e) h (unitary_count n hn hr e h)).trans (le_max_left _ _)
  · exact (hB n hn hr he hc h11 h13 h19 h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3


#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.main

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.unitary_count
