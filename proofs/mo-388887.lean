import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Passing to torsion of an exact sequence

Source: https://mathoverflow.net/questions/388887
Credit: @kieranhiett-maker

The proposed surjectivity fails for abelian groups already at n = 4 with
A = C = ℤ/2. Then C[4] = C and A/4A = A canonically. The lift formula
for the connecting homomorphism δ reads i(δ(q(b))) = 4b. We quantify
over all extensions, so the conclusion applies to every extension class.
-/
namespace OMA.S_mo_388887

abbrev F := ZMod 2

/-- A map obtained by the connecting construction for some short exact
sequence of abelian groups with both ends ℤ/2 and multiplier 4. -/
def Realized (f : F →+ F) : Prop :=
  ∃ (B : Type) (_ : AddCommGroup B) (i : F →+ B) (q : B →+ F),
    Function.Injective i ∧ Function.Surjective q ∧ q.ker = i.range ∧
      ∀ b : B, i (f (q b)) = 4 • b

/-- Every connecting map in this case is zero, and the identity is missed. -/
theorem main : (∀ f : F →+ F, Realized f → f = 0) ∧
    ¬ Realized (AddMonoidHom.id F) := by
  have double (x : F) : 2 • x = 0 := by
    rw [nsmul_eq_mul]
    rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have vanishes : ∀ f : F →+ F, Realized f → f = 0 := by
    rintro f ⟨B, inst, i, q, hi, hq, exactness, lift⟩
    ext c
    obtain ⟨b, rfl⟩ := hq c
    have hk : 2 • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, double]
    rw [exactness] at hk
    obtain ⟨a, ha⟩ := hk
    apply hi
    change i (f (q b)) = i 0
    rw [lift, map_zero, show (4 : ℕ) = 2 * 2 by decide, mul_nsmul, ← ha,
      ← map_nsmul, double, map_zero]
  refine ⟨vanishes, fun h => ?_⟩
  have bad := DFunLike.congr_fun (vanishes _ h) (1 : F)
  exact one_ne_zero (show (1 : F) = 0 from bad)

end OMA.S_mo_388887

#print axioms OMA.S_mo_388887.main
