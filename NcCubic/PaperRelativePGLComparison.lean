/- The action groupoid for the weighted group is the pullback of
the projective action relation to local generators of the cubic.
The isomorphism of arrows commutes with arbitrary scalar extension. -/
module
public import NcCubic.PaperRelativePGLArrows

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family JacobiEquations MvPolynomial
attribute [local instance] coeffFintype
variable {N : ℕ} [NeZero N] {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {X Y : Representative N A}

omit [NeZero N] [Algebra ℂ A] [Algebra ℂ B] in
theorem splitting_map (f : A →+* B) {F : Form N A} {d : Coeff N → A}
    (h : ∑ t, d t * coefficients F t = 1) :
    ∑ t, (f ∘ d) t * coefficients (map f F) t = 1 := by
  simpa only [map_sum,map_mul,map_one,Function.comp_apply,coefficients,coeff_map] using congrArg f h

theorem arrow_lifts {m : Point N A} (h : Arrow m X Y) :
    ∃ x : RelativeGroup.Point N A, projection N A x = m ∧ Carries x X Y := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨d,hd⟩ := X.equation.split_coefficients hN
  obtain ⟨e,he⟩ := Y.equation.split_coefficients hN
  let r := recover m.val X.equation.form Y.equation.form d e
  have hr (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B) :
      ∃ g : Change N B, f ∘ r = RelativeGroup.raw g ∧
        Carries (RelativeGroup.Point.change g) (X.base f.toRingHom) (Y.base f.toRingHom) := by
    obtain ⟨g,hg,hc⟩ := (arrow_iff _ _ _).mp h B f
    have hm : f.toRingHom ∘ m.val = raw g := congrArg Subtype.val hg.symm
    have hf : Change.cubic g (map f.toRingHom X.equation.form) =
        map f.toRingHom Y.equation.form := (RelativeGroup.cubic_raw _
          (X.equation.homogeneous.map f.toRingHom)).symm.trans hc.1
    refine ⟨g,?_,hc⟩
    change f.toRingHom ∘ recover _ _ _ _ _ = _
    rw [recover_base,hm]
    exact recover_raw g (X.equation.homogeneous.map _) (Y.equation.homogeneous.map _)
      hf (splitting_map f.toRingHom hd) (splitting_map f.toRingHom he)
  have hx : RelativeGroup.IsPoint r := by
    apply RelativeGroup.isPoint_local
    intro B _ _ _ f
    obtain ⟨g,hg,_⟩ := hr B f
    rw [hg]
    exact RelativeGroup.raw_point g
  refine ⟨⟨r,hx⟩,Subtype.ext rfl,?_,?_⟩
  · apply RelativeGroup.form_ext
    intro B _ _ _ f
    obtain ⟨g,hg,hc⟩ := hr B f
    rw [RelativeGroup.cubic_base]
    change RelativeGroup.cubic (f ∘ r) _ = _
    rw [hg]
    exact hc.1
  · apply RelativeGroup.tensor_ext
    intro B _ _ _ f
    obtain ⟨g,hg,hc⟩ := hr B f
    rw [RelativeGroup.tensor_base]
    change RelativeGroup.tensor (f ∘ r) _ = _
    rw [hg]
    exact hc.2

theorem recover_projection {x : RelativeGroup.Point N A} (hx : Carries x X Y)
    {d e : Coeff N → A} (hd : ∑ t, d t * coefficients X.equation.form t = 1)
    (he : ∑ t, e t * coefficients Y.equation.form t = 1) :
    recover (projection N A x).val X.equation.form Y.equation.form d e = x.val := by
  apply RelativeGroup.ext_tuple
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := RelativeGroup.Point.lift (RelativeGroup.Point.base f x)
  have hc := hx.base f
  rw [← hg] at hc
  have hf : Change.cubic g (map f.toRingHom X.equation.form) =
      map f.toRingHom Y.equation.form := (RelativeGroup.cubic_raw _
        (X.equation.homogeneous.map f.toRingHom)).symm.trans hc.1
  change f.toRingHom ∘ recover _ _ _ _ _ = _
  rw [recover_base]
  change recover (Point.base f (projection N A x)).val _ _ _ _ =
    (RelativeGroup.Point.base f x).val
  rw [← projection_base,← hg,projection_change]
  exact recover_raw g (X.equation.homogeneous.map _) (Y.equation.homogeneous.map _)
    hf (splitting_map f.toRingHom hd) (splitting_map f.toRingHom he)

theorem arrow_unique {x y : RelativeGroup.Point N A} (hx : Carries x X Y) (hy : Carries y X Y)
    (h : projection N A x = projection N A y) : x = y := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨d,hd⟩ := X.equation.split_coefficients hN
  obtain ⟨e,he⟩ := Y.equation.split_coefficients hN
  apply Subtype.ext
  rw [← recover_projection hx hd he,← recover_projection hy hd he,h]

def arrows (X Y : Representative N A) :
    {x : RelativeGroup.Point N A // Carries x X Y} ≃ {m : Point N A // Arrow m X Y} :=
  Equiv.ofBijective (fun x => ⟨projection N A x.val,arrow_of_carries x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (arrow_unique x.property y.property (congrArg Subtype.val h))
    · rintro ⟨m,hm⟩
      obtain ⟨x,hx,h⟩ := arrow_lifts hm
      exact ⟨⟨x,h⟩,Subtype.ext hx⟩)

theorem arrows_base (f : A →ₐ[ℂ] B) (x : {x : RelativeGroup.Point N A // Carries x X Y}) :
    (arrows (X.base f.toRingHom) (Y.base f.toRingHom)
      ⟨RelativeGroup.Point.base f x.val,x.property.base f⟩).val =
        Point.base f (arrows X Y x).val := rfl

end NcCubic.Paper.RelativePGL
