/- The cubic over a test algebra is the limit of
the same cubic over the finitely generated subalgebras. The transition
maps are affine and each term admits a finite affine cover. -/
module
public import NcCubic.PaperAutSubalgebra
public import NcCubic.PolarDescentBase

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Limits Family Based
open CommRingCat (ofHom)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {R : Type} [CommRing R] (F : Equation (n+1) R) (A : Type) [CommRing A] [Algebra R A]

abbrev I (R A : Type) [CommRing R] [CommRing A] [Algebra R A] := (Index R A)ᵒᵖ

variable {A}

abbrev ring (i : I R A) := i.unop.val
abbrev incl (i : I R A) : ring i →ₐ[R] A := i.unop.val.val
abbrev step {i j : I R A} (f : i ⟶ j) : ring j →ₐ[R] ring i :=
  Subalgebra.inclusion (leOfHom f.unop)
abbrev stage (i : I R A) := source F (ring i)
abbrev fromLimit (i : I R A) := transition F (incl i)
abbrev move {i j : I R A} (f : i ⟶ j) := transition F (step f)

variable (A)

abbrev diagram : I R A ⥤ Scheme where
  obj i := (stage F i).hypersurface
  map f := move F f
  map_id _ := transport_id _ _ rfl _
  map_comp f g := (transition_comp F (step g) (step f)).symm

instance affine {i j : I R A} (f : i ⟶ j) : IsAffineHom ((diagram F A).map f) :=
  transport_affine _ _ _ _

omit [CommRing R] [Algebra R A] in
theorem compact (G : Equation (n+1) A) : CompactSpace G.hypersurface := by
  let U := (cover G).openCover
  have : Finite U.I₀ := inferInstanceAs (Finite (Fin (n+1)))
  have : ∀ i, CompactSpace (U.X i) := fun i =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (G.Chart i))))
  exact U.compactSpace

instance stage_compact (i : I R A) : CompactSpace ((diagram F A).obj i) :=
  compact (ring i) (stage F i)

instance stage_separated (i : I R A) : QuasiSeparatedSpace ((diagram F A).obj i) := by
  change QuasiSeparatedSpace (stage F i).hypersurface
  infer_instance

abbrev familyCone : Cone (diagram F A) where
  pt := (source F A).hypersurface
  π := {
    app i := fromLimit F i
    naturality i j f := by
      exact (Category.id_comp (fromLimit F j)).trans (transition_comp F (step f) (incl i)).symm }

abbrev overBase : diagram F A ⟶ (Functor.const _).obj (Spec (CommRingCat.of R)) where
  app i := proj F (ring i) ≫ projection F
  naturality i j f := by
    change move F f ≫ proj F (ring j) ≫ projection F =
      (proj F (ring i) ≫ projection F) ≫ 𝟙 _
    rw [Category.comp_id,← Category.assoc,transition_proj]

variable {A}

abbrev baseCone (s : Cone (diagram F A)) : Cone (bases R A) where
  pt := s.pt
  π := {
    app i := s.π.app i ≫ projection (stage F i)
    naturality i j f := by
      change 𝟙 s.pt ≫ s.π.app j ≫ projection (stage F j) =
        (s.π.app i ≫ projection (stage F i)) ≫ Spec.map (ofHom (step f).toRingHom)
      rw [Category.id_comp,Category.assoc _ (projection (stage F i))]
      rw [← transport_projection (stage F j) (stage F i) (step f).toRingHom (form_map F (step f))]
      exact (s.w_assoc f _).symm }

def fixed (s : Cone (diagram F A)) : s.pt ⟶ F.hypersurface :=
  let i := Classical.arbitrary (I R A)
  s.π.app i ≫ proj F (ring i)

theorem fixed_eq (s : Cone (diagram F A)) (i : I R A) :
    fixed F s = s.π.app i ≫ proj F (ring i) := by
  let j := Classical.arbitrary (I R A)
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs j i
  change s.π.app j ≫ _ = _
  rw [← s.w f,← s.w g,Category.assoc,Category.assoc]
  exact congrArg (s.π.app k ≫ ·) ((transition_proj F (step f)).trans
    (transition_proj F (step g)).symm)

def baseLift (s : Cone (diagram F A)) : s.pt ⟶ Spec (CommRingCat.of A) :=
  (isLimit R A).lift (baseCone F s)

theorem baseLift_eq (s : Cone (diagram F A)) (i : I R A) :
    baseLift F s ≫ Spec.map (ofHom (incl i).toRingHom) = s.π.app i ≫ projection (stage F i) :=
  (isLimit R A).fac (baseCone F s) i

theorem fixed_commutes (s : Cone (diagram F A)) :
    fixed F s ≫ projection F = baseLift F s ≫ toBase R A := by
  let i := Classical.arbitrary (I R A)
  have he : Spec.map (ofHom (incl i).toRingHom) ≫ toBase R (ring i) = toBase R A := by
    rw [toBase,← Spec.map_comp]
    rfl
  rw [fixed_eq F s i,Category.assoc,(square F (ring i)).w,← he,
    ← Category.assoc (baseLift F s),baseLift_eq,Category.assoc _ (projection (stage F i))]

def lift (s : Cone (diagram F A)) : s.pt ⟶ (source F A).hypersurface :=
  (square F A).lift _ _ (fixed_commutes F s)

theorem lift_proj (s : Cone (diagram F A)) : lift F s ≫ proj F A = fixed F s :=
  (square F A).lift_fst _ _ _

theorem lift_projection (s : Cone (diagram F A)) :
    lift F s ≫ projection (source F A) = baseLift F s := (square F A).lift_snd _ _ _

def familyLimit (A : Type) [CommRing A] [Algebra R A] : IsLimit (familyCone F A) where
  lift s := lift F s
  fac s i := by
    apply (square F (ring i)).hom_ext
    · rw [Category.assoc,transition_proj,lift_proj,fixed_eq F s i]
    · rw [Category.assoc,transport_projection,← Category.assoc,lift_projection,baseLift_eq]
  uniq s m hm := by
    apply (square F A).hom_ext
    · let i := Classical.arbitrary (I R A)
      rw [lift_proj,fixed_eq F s i,← hm i,Category.assoc,transition_proj]
    · rw [lift_projection]
      apply (isLimit R A).hom_ext
      intro i
      change (m ≫ projection _) ≫ Spec.map (ofHom (incl i).toRingHom) = _
      rw [Category.assoc,← transport_projection _ _ _ (form_map F (incl i)),← Category.assoc]
      exact (congrArg (· ≫ projection (stage F i)) (hm i)).trans (baseLift_eq F s i).symm

end NcCubic.Paper.SchemeAut.Approximation
