/- Local frames on a projective chart are specified by one unit,
namely the coefficient of its indexing monomial. -/
module
public import NcCubic.PaperRelativePGLCoordinatesLaw

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V T : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) (c : CoordinatesLaw D) (d : Coeff N)

abbrev patch := openObject (X := V) (D.chart d)
abbrev lifted := openObject (X := U) (p.left ⁻¹ᵁ D.chart d)
abbrev patchInc : D.patch d ⟶ V := inc (D.chart d)
abbrev liftedInc : D.lifted d ⟶ U := inc (p.left ⁻¹ᵁ D.chart d)

def restrict : D.lifted d ⟶ D.patch d :=
  Over.homMk (p.left ∣_ D.chart d) (by
    change _ ≫ (D.chart d).ι ≫ V.hom = (p.left ⁻¹ᵁ D.chart d).ι ≫ U.hom
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,Over.w])

theorem restrict_inc : D.restrict d ≫ D.patchInc d = D.liftedInc d ≫ p :=
  Over.OverMorphism.ext (morphismRestrict_ι _ _)

theorem patch_image (y : T ⟶ D.patch d) :
    Set.range (y ≫ D.patchInc d).left ⊆ D.chart d :=
  (through_iff _ _).mp ⟨y,rfl⟩

theorem lifted_image (x : T ⟶ D.lifted d) :
    Set.range ((x ≫ D.liftedInc d) ≫ p).left ⊆ D.chart d := by
  rw [Category.assoc,← D.restrict_inc,← Category.assoc]
  exact D.patch_image _ _

theorem through {x : T ⟶ U} {y : T ⟶ D.patch d} (h : x ≫ p = y ≫ D.patchInc d) :
    ∃ z : T ⟶ D.lifted d, z ≫ D.liftedInc d = x ∧ z ≫ D.restrict d = y := by
  have hv : Set.range (x ≫ p).left ⊆ D.chart d := h.symm ▸ D.patch_image d y
  obtain ⟨z,hz⟩ := (through_iff (p.left ⁻¹ᵁ D.chart d) x).mpr (by
    rintro _ ⟨t,rfl⟩
    exact hv ⟨t,rfl⟩)
  refine ⟨z,hz,(cancel_mono (D.patchInc d)).mp ?_⟩
  rw [Category.assoc,D.restrict_inc,← Category.assoc,show z ≫ D.liftedInc d = x from hz,h]

include c
theorem prescribe [IsAffine T.left] (y : T ⟶ D.patch d) (u : (Global T)ˣ) :
    ∃ z : T ⟶ D.lifted d, D.coefficient d (z ≫ D.liftedInc d) = u ∧ z ≫ D.restrict d = y := by
  obtain ⟨x,hx⟩ := D.lifts T _ d (D.patch_image d y)
  have h : Set.range (x ≫ p).left ⊆ D.chart d := hx.symm ▸ D.patch_image d y
  obtain ⟨v,hv⟩ := c.unit d T x h
  obtain ⟨w,hw⟩ := c.scale T x (u*v⁻¹)
  have he : w ≫ p = y ≫ D.patchInc d := by
    rw [← hx,eq_comm,D.same T x w d h,hw,scale_class]
  obtain ⟨z,hz,hz'⟩ := D.through d he
  refine ⟨z,?_,hz'⟩
  rw [hz,coefficient,hw]
  change coefficients ((D.read T x).equation.scale (u*v⁻¹)).form d = _
  change (v : Global T) = coefficients (D.read T x).equation.form d at hv
  rw [scale_coeff,← hv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]

theorem lift_ext [IsAffine T.left] {z w : T ⟶ D.lifted d}
    (ha : D.coefficient d (z ≫ D.liftedInc d) = D.coefficient d (w ≫ D.liftedInc d))
    (hb : z ≫ D.restrict d = w ≫ D.restrict d) : z = w := by
  have he : (z ≫ D.liftedInc d) ≫ p = (w ≫ D.liftedInc d) ≫ p := by
    rw [Category.assoc,Category.assoc,← D.restrict_inc,← Category.assoc,hb,Category.assoc]
  obtain ⟨u,hu⟩ := (localClass_eq_iff _ _).mp ((D.same T _ _ d (D.lifted_image d z)).mp he)
  have h1 : u = 1 := by
    apply Units.ext
    apply (c.unit d T _ (D.lifted_image d z)).mul_left_inj.mp
    rw [Units.val_one,one_mul]
    change (u : Global T) * D.coefficient d (z ≫ D.liftedInc d) = _
    conv_rhs => rw [ha]
    unfold coefficient
    rw [← hu]
    exact (scale_coeff d _ _).symm
  rw [h1,Representative.scale_one] at hu
  exact (cancel_mono (D.liftedInc d)).mp (c.injective T hu)

end NcCubic.Paper.RelativePGL.Framing
