/- Evaluate the component constants using any admissible local lift. -/
module
public import NcCubic.PaperLifting

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
open Scheme.IdealSheafData
open Geometry.AffineSmoothness
attribute [local instance] secAlg connected_open
set_option maxHeartbeats 600000
variable {n d q : ℕ} {I : (P n).IdealSheafData} {F h : A0 n d}
    (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))] [Smooth (projection I)]
    (hd : Positive I) (hq : 1 ≤ q) {t : Sec (I^q)}

omit [Smooth (projection I)] in
theorem underlying_mem (x : I.subscheme) {U : (P n).Opens} (hx : I.subschemeι x ∈ U) :
    underlying I q hq x ∈ (I^q).subschemeι ⁻¹ᵁ U := by
  change (I^q).subschemeι ((inclusion (powers_le I q hq)) x) ∈ U
  rw [← Scheme.Hom.comp_apply,inclusion_subschemeι]
  exact hx

theorem evaluate_rep (x : I.subscheme) {U : (P n).Opens} (hx : I.subschemeι x ∈ U)
    (c : ℂ) (hc : Rep (I^q) t (coefficientMap (base n) U c)) :
    valuesEquiv I q hq hd t (.mk x) = c := by
  let W := (I^q).subschemeι ⁻¹ᵁ U
  let V := piece (underlying I q hq x)
  have : Nonempty (V ⊓ W : (I^q).subscheme.Opens) :=
    ⟨⟨_,piece_mem _,underlying_mem hq x hx⟩⟩
  have he := equiv_spec I q hq hd t x
  have h' : atOpen W t = coefficientMap (projection (I^q)) W c :=
    hc.symm.trans (pull_const _ _ _ _)
  apply (coefficientMap (projection (I^q)) (V ⊓ W)).injective
  rw [← res_const _ (inf_le_left : V ⊓ W ≤ V),← he,res_atOpen,
    ← res_const _ (inf_le_right : V ⊓ W ≤ W),← h',res_atOpen]

include hn hi in
theorem Solution.evaluate (hs : Solution I F q h t) (j : Fin (n+1))
    (x : I.subscheme) (hx : I.subschemeι x ∈ coordinateOpen j)
    (c : ℂ) (hc : Correct I F (q+1) h j (coefficientMap (base n) (coordinateOpen j) c)) :
    valuesEquiv I q hq hd t (.mk x) = c := by
  obtain ⟨b,hb,he⟩ := hs j
  have hdiff := compatible hn hi (aff j) j j le_rfl le_rfl hc he
  rw [res_id,res_id] at hdiff
  exact evaluate_rep hd hq x hx c (((pull_eq (I^q) (aff j) _ _).mpr hdiff).trans hb)

end NcCubic.Paper.Lifting
