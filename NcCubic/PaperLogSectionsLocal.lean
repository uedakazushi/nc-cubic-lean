/- Euler contraction in sections of the exterior algebra sheaf.
The calculation with Kähler differentials applies on each affine
overlap. -/
module
public import NcCubic.PaperLogSectionsScale
public import NcCubic.PaperVanishingAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory LowTwist
open LowTwist.Variety (coeff res)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ}
    {U V : X.Opens} (d : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(X,U))

def localForm (d : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(X,U)) :
    Γ(differentialForms f p,U) :=
  ∑ i : Fin (p+1), (-1 : ℤ) ^ (i : ℕ) •
    ((d i : Γ(X,U)) * q i) • basicForm f p (fun j => q (i.succAbove j))

theorem localForm_restrict (h : V ≤ U) :
    restrict (differentialForms f p) h (localForm f d q) =
      localForm f d (fun i => res h (q i)) := by
  rw [restrict,localForm,localForm,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,Scheme.Modules.map_smul,basicForm_restrict]
  simp only [map_mul,map_natCast]
  rfl

theorem localForm_affine (hU : IsAffineOpen U) :
    let := (coeff f U).toAlgebra
    (affineComparison f p).equiv U hU (localForm f d q) =
      euler (LowTwist.d (coeff f U)) d q := by
  let := (coeff f U).toAlgebra
  rw [localForm,map_sum,euler,eulerWedge_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_smul,Comparison.basic]
  rfl

theorem localForm_scale (hU : IsAffineOpen U) (u v : Γ(X,U)) (h : u * v = 1) :
    localForm f d (fun i => u ^ d i * q i) = u ^ (∑ i, d i) • localForm f d q := by
  let := (coeff f U).toAlgebra
  apply ((affineComparison f p).equiv U hU).injective
  rw [map_smul,localForm_affine,localForm_affine,euler_scale _ d q u v h]

end NcCubic.Paper.Log.Sections
