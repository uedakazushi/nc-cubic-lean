/- A separated cubic has an ambient coordinate plane of Hessian
rank at most three. The other block lies in every such kernel. -/
module

public import NcCubic.PaperHessianTensor
public import NcCubic.PaperHessianForms

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module
open HessianProjector (proj rank bilinear)
variable {F : CubicPolynomial 6} (hF : F.IsHomogeneous 3)
    (hi : HasIsolatedGradientZero F)

include hF hi in
theorem contains (h : Separated F) : ContainsPlane F := by
  obtain ⟨b,g,hg,he⟩ := h
  let D := Split.datum hg b he
  have hc := (CubicJacobi.jacobi_iff_hessians_compatible F D.tensor hF hi).mp
    (normalForm_satisfiesJacobi _ _ D.form)
  have hs := bilinear b F D.tensor D.block hc
  apply (plane_iff hF).mpr
  refine ⟨(proj b).range,rank b,?_⟩
  rintro _ ⟨x,rfl⟩
  have hk : (proj b).ker ≤ (third hF (proj b x)).ker := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply LinearMap.ext
    intro w
    have e : third hF w (proj b x) v = third hF w x (proj b v) := hs w x v
    rw [(cubic hF hi).flip,swap hF (proj b x) w,e,hv,map_zero,LinearMap.zero_apply]
  have hd := (third hF (proj b x)).finrank_range_add_finrank_ker
  have hp := (proj b).finrank_range_add_finrank_ker
  rw [rank] at hp
  have hu := Submodule.finrank_mono hk
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hu _).trans (hd.trans hp.symm).le)

end NcCubic.Paper.HessianPlane
