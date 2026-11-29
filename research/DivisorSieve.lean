import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace E1052DivisorSieve

/-- A second prime r equal to 4 modulo 5 consumes another unit of the 5-budget. -/
theorem exclude {W : ℕ → ℕ → ℕ} (addW : ∀ b x y, x≠0 → y≠0 → W b (x*y)=W b x+W b y)
    (recW : ∀ b p, p.Prime → 5≤p → W b p=W b (p+1)+(if b=p then 1 else 0))
    {e l r : ℕ} (he : e%4=2) (hl : Odd l) (h5 : 5 ∣ 3^e+1)
    (budget : W 5 (3^e+1) ≤ 1) (pr : r.Prime) (big : 5<r)
    (five : 5 ∣ r+1) (root : (3 : ZMod r)^(2*l) = -1) : ¬ l ∣ e := by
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
  have mono {x y : ℕ} (xy : x∣y) (ny : y≠0) : W 5 x ≤ W 5 y := by
    obtain ⟨z,rfl⟩ := xy
    rw [addW 5 x z (left_ne_zero_of_mul ny) (right_ne_zero_of_mul ny)]
    omega
  have w5 := recW 5 5 (by decide) (by decide)
  have wr := recW 5 r pr (by omega)
  have m := mono five (Nat.succ_ne_zero r)
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) pr).mpr (by omega)
  have m2 := mono (cop.mul_dvd_of_dvd_of_dvd h5 dr) (Nat.succ_ne_zero _)
  rw [addW 5 5 r (by decide) pr.ne_zero] at m2
  change W 5 5 = W 5 6 + 1 at w5
  omega

theorem certificate_271 : Nat.Prime 7589 ∧ 5 ∣ 7589+1 ∧ (3 : ZMod 7589)^(2*271) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_277 : Nat.Prime 1109 ∧ 5 ∣ 1109+1 ∧ (3 : ZMod 1109)^(2*277) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_307 : Nat.Prime 1229 ∧ 5 ∣ 1229+1 ∧ (3 : ZMod 1229)^(2*307) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_487 : Nat.Prime 1949 ∧ 5 ∣ 1949+1 ∧ (3 : ZMod 1949)^(2*487) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_577 : Nat.Prime 2309 ∧ 5 ∣ 2309+1 ∧ (3 : ZMod 2309)^(2*577) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char
theorem certificate_727 : Nat.Prime 2909 ∧ 5 ∣ 2909+1 ∧ (3 : ZMod 2909)^(2*727) = -1 := by refine ⟨by norm_num, by decide, ?_⟩; reduce_mod_char

end E1052DivisorSieve
#print axioms E1052DivisorSieve.exclude
