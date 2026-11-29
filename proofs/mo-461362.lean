import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Parametrizing a square equal to a ternary cubic
Source: https://mathoverflow.net/questions/461362
Credit: @kieranhiett-maker

A ternary cubic is specified by its ten coefficients in the order below.
On the chart where the last coordinate is nonzero, normalize the direction
to (u,v,1). The map from (u,v,t) is polynomial, with a rational inverse
where the square root and the last coordinate are both nonzero.
-/
namespace OMA.S_mo_461362

def cubic {K : Type*} [CommRing K] (c : Fin 10 → K) (x y z : K) : K :=
  c 0*x^3 + c 1*x^2*y + c 2*x^2*z + c 3*x*y^2 + c 4*x*y*z +
  c 5*x*z^2 + c 6*y^3 + c 7*y^2*z + c 8*y*z^2 + c 9*z^3

/-- The output is (first coordinate, second coordinate, last coordinate, square root). -/
def chart {K : Type*} [CommRing K] (c : Fin 10 → K) (u v t : K) : K × K × K × K :=
  let h := cubic c u v 1
  (t^2*h*u, t^2*h*v, t^2*h, t^3*h^2)

private theorem scale {K : Type*} [CommRing K] (c : Fin 10 → K) (a x y z : K) :
      cubic c (a*x) (a*y) (a*z) = a^3 * cubic c x y z := by
    unfold cubic
    ring

theorem main :
    (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v w : K),
      let h := cubic c u v w
      (h^2)^2 = cubic c (h*u) (h*v) (h*w)) ∧
    (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v t : K),
      let P := chart c u v t
      P.2.2.2^2 = cubic c P.1 P.2.1 P.2.2.1) ∧
    (∀ (K : Type*) [Field K] (c : Fin 10 → K) (x y z w : K),
      z ≠ 0 → w ≠ 0 → w^2 = cubic c x y z →
      chart c (x/z) (y/z) (z^2/w) = (x,y,z,w)) ∧
    (∀ (K : Type*) [Field K] (c : Fin 10 → K) (u v t : K),
      t ≠ 0 → cubic c u v 1 ≠ 0 →
      let P := chart c u v t
      (P.1/P.2.2.1, P.2.1/P.2.2.1, P.2.2.1^2/P.2.2.2) = (u,v,t)) := by
  constructor
  · intro K _ c u v w
    change (cubic c u v w ^ 2)^2 = _
    rw [scale]
    ring
  constructor
  · intro K _ c u v t
    let h := cubic c u v 1
    change (t^3*h^2)^2 = cubic c (t^2*h*u) (t^2*h*v) (t^2*h)
    rw [show cubic c (t^2*h*u) (t^2*h*v) (t^2*h) = (t^2*h)^3*h by
      simpa [h] using scale c (t^2*h) u v 1]
    ring
  constructor
  · intro K _ c x y z w hz hw eq
    have homog := scale c z (x/z) (y/z) 1
    rw [show z*(x/z) = x by field_simp, show z*(y/z) = y by field_simp, mul_one] at homog
    have hval : cubic c (x/z) (y/z) 1 = w^2/z^3 := by
      apply (eq_div_iff (pow_ne_zero _ hz)).2
      rw [eq, homog, mul_comm]
    simp only [chart, hval, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · intro K _ c u v t ht hh
    simp only [chart, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

end OMA.S_mo_461362

#print axioms OMA.S_mo_461362.main
