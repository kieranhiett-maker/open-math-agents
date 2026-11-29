import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace E1052DivisorSieve

/-- Divisibility of nonzero integers gives monotonicity of the additive weight. -/
private theorem weight_le {W : ℕ → ℕ → ℕ}
    (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    {x y : ℕ} (xy : x∣y) (ny : y≠0) : W 5 x ≤ W 5 y := by
  obtain ⟨z,rfl⟩ := xy
  rw [addW 5 x z (left_ne_zero_of_mul ny) (right_ne_zero_of_mul ny)]
  omega

/-- If q divides p+1, its weight passes to the prime p. -/
theorem weight_step {W : ℕ → ℕ → ℕ}
    (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {q p : ℕ} (prime : p.Prime) (large : 5≤p) (link : q∣p+1) :
    W 5 q ≤ W 5 p := by
  have h := weight_le addW link (Nat.succ_ne_zero p)
  rw [recW 5 p prime large]
  omega

theorem exclude_of_positive {W : ℕ → ℕ → ℕ} (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {e l r : ℕ} (he : e%4=2) (hl : Odd l) (h5 : 5 ∣ 3^e+1)
    (budget : W 5 (3^e+1) ≤ 1) (pr : r.Prime) (big : 5<r)
    (positive : 0 < W 5 r) (root : (3 : ZMod r)^(2*l) = -1) : ¬ l ∣ e := by
  intro d
  obtain ⟨v,hv⟩ := d
  have vmod : v%4=2 := by
    have h := hl
    rw [Nat.odd_iff] at h
    rw [hv,Nat.mul_mod] at he
    have hl4 : l%4=1 ∨ l%4=3 := by omega
    have : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
    rcases hl4 with hl4|hl4 <;> rcases this with h|h|h|h <;> simp_all
  have vo : Odd (v/2) := ⟨v/4,by omega⟩
  have ve : v=2*(v/2) := by omega
  have eq : e=(2*l)*(v/2) := by calc
    _ = l*(2*(v/2)) := hv.trans (congrArg (l*·) ve)
    _ = _ := by ring
  have dr : r ∣ 3^e+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [eq,pow_mul,root,vo.neg_one_pow,neg_add_cancel]
  have w5 := recW 5 5 (by decide) (by decide)
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) pr).mpr (by omega)
  have m2 := weight_le addW (cop.mul_dvd_of_dvd_of_dvd h5 dr) (Nat.succ_ne_zero _)
  rw [addW 5 5 r (by decide) pr.ne_zero] at m2
  change W 5 5 = W 5 6 + 1 at w5
  omega

theorem exclude {W : ℕ → ℕ → ℕ} (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {e l r : ℕ} (he : e%4=2) (hl : Odd l) (h5 : 5 ∣ 3^e+1)
    (budget : W 5 (3^e+1) ≤ 1) (pr : r.Prime) (big : 5<r)
    (five : 5 ∣ r+1) (root : (3 : ZMod r)^(2*l) = -1) : ¬ l ∣ e := by
  have seed : 0 < W 5 5 := by
    have h := recW 5 5 (by decide) (by decide)
    change W 5 5 = W 5 6 + 1 at h
    omega
  exact exclude_of_positive addW recW he hl h5 budget pr big
    (seed.trans_le (weight_step addW recW pr big.le five)) root

theorem exclude_two_steps {W : ℕ → ℕ → ℕ} (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {e l r q : ℕ} (he : e%4=2) (hl : Odd l) (h5 : 5 ∣ 3^e+1)
    (budget : W 5 (3^e+1) ≤ 1) (pr : r.Prime) (big : 5<r)
    (pq : q.Prime) (hq : 5≤q) (link : q∣r+1) (five : 5∣q+1) (root : (3 : ZMod r)^(2*l) = -1) : ¬ l ∣ e := by
  have h := recW 5 5 (by decide) (by decide)
  change W 5 5 = W 5 6 + 1 at h
  have pos : 0 < W 5 5 := by omega
  exact exclude_of_positive addW recW he hl h5 budget pr big
    ((pos.trans_le (weight_step addW recW pq hq five)).trans_le
      (weight_step addW recW pr big.le link)) root

/-- The chain 5737 → 19 → 5 rules out 239 as a divisor of e. -/
theorem exclude_239 {W : ℕ → ℕ → ℕ}
    (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {e : ℕ} (he : e%4=2) (h5 : 5 ∣ 3^e+1) (budget : W 5 (3^e+1) ≤ 1) :
    ¬ 239 ∣ e := by
  apply exclude_two_steps (r:=5737) (q:=19) addW recW he (by decide) h5 budget
    (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  reduce_mod_char

theorem certificate_271 : Nat.Prime 7589 ∧ 5 ∣ 7589+1 ∧ (3 : ZMod 7589)^(2*271) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_277 : Nat.Prime 1109 ∧ 5 ∣ 1109+1 ∧ (3 : ZMod 1109)^(2*277) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_307 : Nat.Prime 1229 ∧ 5 ∣ 1229+1 ∧ (3 : ZMod 1229)^(2*307) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_487 : Nat.Prime 1949 ∧ 5 ∣ 1949+1 ∧ (3 : ZMod 1949)^(2*487) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_577 : Nat.Prime 2309 ∧ 5 ∣ 2309+1 ∧ (3 : ZMod 2309)^(2*577) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_727 : Nat.Prime 2909 ∧ 5 ∣ 2909+1 ∧ (3 : ZMod 2909)^(2*727) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char

end E1052DivisorSieve
#print axioms E1052DivisorSieve.exclude

#print axioms E1052DivisorSieve.exclude_239
