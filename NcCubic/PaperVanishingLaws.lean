/- The chart values of a p-form pulled to the cone are alternating,
horizontal and homogeneous of weight −p. -/
module

public import NcCubic.PaperVanishingCoordinates
public import NcCubic.PaperVanishingWeight

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial Matrix
variable {r n p : ℕ} {Z : Variety r n}
    (u : Z.Args p) (a : Idx r) (ha : u.x.coord a ≠ 0)

theorem probe_horizontal (w : Z.chartForms a p) (j : Fin p) (hj : u.v j = u.x.coord) :
    (probe u a ha).value w = 0 := by
  induction w using chart_induction Z a with
  | base I =>
    rw [coordWedge_value]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [hj,dn_radial _ _ ha]
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add,hv,hw,zero_add]
  | smul c w hw => rw [Probe.value_smul,hw,mul_zero]

theorem probe_skew (w : Z.chartForms a p) (σ : Equiv.Perm (Fin p)) :
    (probe (u.perm σ) a ha).value w = Equiv.Perm.sign σ • (probe u a ha).value w := by
  induction w using chart_induction Z a with
  | base I =>
    refine (Z.coordWedge_value a (u.perm σ) ha I).trans ?_
    rw [Z.coordWedge_value a u ha I]
    exact (Matrix.det_permute' σ
      (Matrix.of fun i j => dn u.x a (u.v j) (I i))).trans (by simp [Units.smul_def])
  | zero => rw [map_zero,map_zero,smul_zero]
  | add v w hv hw => rw [map_add,map_add,hv,hw,smul_add]
  | smul c w hw =>
    rw [Probe.value_smul,Probe.value_smul,hw]
    have h (c d : ℂ) : c * (Equiv.Perm.sign σ • d) = Equiv.Perm.sign σ • (c*d) := by
      simp only [Units.smul_def,zsmul_eq_mul]
      ring
    exact h _ _

theorem cEv_scale (x : Z.Point) {a : Idx r} (h : x.coord a ≠ 0)
    {t : ℂ} {ht : t ≠ 0} (h' : (scale x t ht).coord a ≠ 0) :
    cEv (scale x t ht) a h' = cEv x a h := by
  apply hom_ext
  · intro c
    rw [cEv_coeff,cEv_coeff]
  intro j
  rw [cEv_ratio,cEv_ratio]
  exact mul_div_mul_left _ _ ht

theorem dn_scale (x : Z.Point) {a : Idx r} (h : x.coord a ≠ 0)
    {t : ℂ} (ht : t ≠ 0) (v : Vec r) (i : Idx r) :
    t * dn (scale x t ht) a v i = dn x a v i := by
  simp [dn,scale,Point.coord]
  change x.val a ≠ 0 at h
  field_simp

theorem probe_scale (w : Z.chartForms a p) (t : ℂ) (ht : t ≠ 0)
    (ha' : (u.scale t ht).x.coord a ≠ 0) :
    t^p * (probe (u.scale t ht) a ha').value w = (probe u a ha).value w := by
  induction w using chart_induction Z a with
  | base I =>
    rw [coordWedge_value,coordWedge_value]
    let M := Matrix.of fun i j => dn (u.scale t ht).x a ((u.scale t ht).v j) (I i)
    have he := M.det_smul t
    rw [Fintype.card_fin] at he
    apply he.symm.trans
    apply congrArg Matrix.det
    ext i j
    exact dn_scale u.x ha ht (u.v j) (I i)
  | zero => rw [map_zero,map_zero,mul_zero]
  | add v w hv hw => rw [map_add,map_add,mul_add,hv,hw]
  | smul c w hw =>
    rw [Probe.value_smul,Probe.value_smul,mul_left_comm,hw]
    exact congrArg (fun f : Z.R a →+* ℂ => f c * _) (cEv_scale u.x ha (t := t) (ht := ht) ha')

end NcCubic.Paper.LowTwist.Variety
