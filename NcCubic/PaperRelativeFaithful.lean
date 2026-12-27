/- Faithfulness for a cartesian source square. The descent argument
is adapted from StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.
OpenSubgroupoidQuotientStack, §§ Faithful and QuotientFaithful, Apache-2.0.
Only functoriality and full faithfulness of the presentations are needed here. -/
module
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.PresentationFullyFaithful

@[expose] public section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory CategoryTheory.Limits Opposite
universe u
section Faithful

universe u1 v1 w1 u2 u3 u4 v2

open CategoryTheory.Functor CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- **A locally injective morphism of sheaves of types is injective on sections.**  Local
injectivity of a morphism of presheaves whose source and target are sheaves is injectivity of
each of its components. -/
private theorem injective_app_of_isLocallyInjective
    {D : Type u1} [Category.{v1} D] (J : GrothendieckTopology D)
    {P Q : Dᵒᵖ ⥤ Type w1} (φ : P ⟶ Q)
    (hP : Presheaf.IsSheaf J P) (hQ : Presheaf.IsSheaf J Q)
    [Presheaf.IsLocallyInjective J φ] (X : Dᵒᵖ) :
    Function.Injective (φ.app X) := by
  let ψ : (⟨P, hP⟩ : Sheaf J (Type w1)) ⟶ ⟨Q, hQ⟩ := ⟨φ⟩
  have : Sheaf.IsLocallyInjective ψ := inferInstanceAs (Presheaf.IsLocallyInjective J φ)
  exact (Sheaf.isLocallyInjective_iff_injective ψ).1 inferInstance X

/-- **Local injectivity of a morphism of presheaves on a slice site from injectivity over the
members of a covering sieve.**  If the component of `φ` at every object of `𝒞/U` lying over a
member of a covering sieve of `U` is injective, then `φ` is locally injective for the inherited
topology: the equalizer sieve of two sections identified by `φ` contains the pullback of that
covering sieve. -/
private theorem isLocallyInjective_of_cover_injective
    {D : Type u1} [Category.{v1} D] (J : GrothendieckTopology D)
    {U : D} {P Q : (Over U)ᵒᵖ ⥤ Type w1} (φ : P ⟶ Q)
    (R : Sieve U) (hR : R ∈ J U)
    (h : ∀ {V} (f : V ⟶ U), R f → Function.Injective (φ.app (op (Over.mk f)))) :
    Presheaf.IsLocallyInjective (J.over U) φ := by
  constructor
  intro X a b hab
  obtain ⟨X⟩ := X
  apply (J.over U).superset_covering _
    (J.overEquiv_symm_mem_over X (R.pullback X.hom) (J.pullback_stable X.hom hR))
  intro Y k hk
  have hk' : R (k.left ≫ X.hom) := (Sieve.overEquiv_symm_iff _ k).1 hk
  have hb := h Y.hom (by simpa using hk')
  apply hb
  change φ.app (op Y) (P.map k.op a) = φ.app (op Y) (P.map k.op b)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hab]

/-- **Injectivity of the map a functor induces on a hom-set transfers along isomorphisms of the
two endpoints.** -/
private theorem map_injective_of_iso
    {X : Type u1} {Y : Type u2} [Category.{v1} X] [Category.{v2} Y]
    (F : X ⥤ Y) {x y x' y' : X} (ex : x ≅ x') (ey : y ≅ y')
    (h : Function.Injective (F.map : (x' ⟶ y') → _)) :
    Function.Injective (F.map : (x ⟶ y) → _) := by
  intro m n hmn
  have he : ex.inv ≫ m ≫ ey.hom = ex.inv ≫ n ≫ ey.hom :=
    h (by simp only [Functor.map_comp, hmn])
  simpa using congrArg (fun a => ex.hom ≫ a ≫ ey.inv) he

/-- **A 1-morphism of stacks in groupoids which is injective on fibre hom-sets over a covering
is faithful.**

By Stacks 003Z (1) faithfulness is tested on the fibres.  On the fibre over `U` the hypothesis
makes the induced morphism of the sheaves `Mor(x, y)` of Stacks 02ZG locally injective, hence
injective on sections because both are sheaves; evaluating at the terminal object of `𝒞/U` and
transporting along the canonical isomorphisms of pullback fibres along the identity gives
injectivity of the fibre functor on the hom-set from `x` to `y`. -/
private theorem faithful_of_locally_injective
    {D : Type u1} [Category.{v1} D]
    {A₁ : Type u2} {A₂ : Type u3} [Category.{w1} A₁] [Category.{w1} A₂]
    {p : A₁ ⥤ D} {q : A₂ ⥤ D} [p.IsFibered] [q.IsFibered]
    {F : A₁ ⥤ A₂} (hF : p.IsFibredOneMorphism q F)
    (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids)
    (J : GrothendieckTopology D) (hps : p.IsStack J) (hqs : q.IsStack J)
    (hlocal : ∀ U (x y : p.Fiber U), ∃ R ∈ J U, ∀ {V} (f : V ⟶ U), R f →
      Function.Injective ((fiberFunctorOfCompEq hF.comp_eq V).map :
        (pullbackFiber p x f ⟶ pullbackFiber p y f) → _)) :
    F.Faithful := by
  rw [IsFiberedInGroupoids.faithful_iff_forall_fiber p q hp hq F hF.comp_eq]
  intro U
  suffices hh : ∀ x y : p.Fiber U,
      Function.Injective ((fiberFunctorOfCompEq hF.comp_eq U).map : (x ⟶ y) → _) from
    ⟨fun {x y} {m n} hmn => hh x y hmn⟩
  intro x y
  obtain ⟨R, hR, hl⟩ := hlocal U x y
  have hli : Presheaf.IsLocallyInjective ((J.over U)) (hF.morPresheafMap x y) :=
    isLocallyInjective_of_cover_injective J _ R hR (fun {V} f hf => by
      let e := (hF.mapPullbackFiberIso x f).symm.homCongr (hF.mapPullbackFiberIso y f).symm
      exact e.injective.comp (hl f hf))
  have hb := injective_app_of_isLocallyInjective (J.over U) (hF.morPresheafMap x y)
    (hps.isMorSheaf U x y) (hqs.isMorSheaf U _ _) (op (Over.mk (𝟙 U)))
  let e := (hF.mapPullbackFiberIso x (𝟙 U)).symm.homCongr
    (hF.mapPullbackFiberIso y (𝟙 U)).symm
  have hh : Function.Injective ((fiberFunctorOfCompEq hF.comp_eq U).map :
      (pullbackFiber p x (𝟙 U) ⟶ pullbackFiber p y (𝟙 U)) → _) :=
    (e.injective.of_comp_iff _).1 hb
  exact map_injective_of_iso _ (pullbackFiberIdIso x).symm (pullbackFiberIdIso y).symm hh

/-- **The Grothendieck construction of a componentwise faithful strong transformation of
pseudofunctors is faithful.**  Two arrows with the same image have the same component on the
base, and their fibre components become equal after cancelling the invertible naturality
constraint, so componentwise faithfulness identifies them. -/
private theorem cogrothendieckMapFaithful
    {D : Type u1} [Category.{v1} D]
    {P Q : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{w1, u2}} (α : P ⟶ Q)
    (hα : ∀ T, (α.app ⟨op T⟩).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map α).Faithful := by
  constructor
  intro X Y f g h
  obtain ⟨fb, ff⟩ := f
  obtain ⟨gb, gf⟩ := g
  have hb : fb = gb := congrArg (fun k => k.base) h
  subst hb
  have hfib : ((CoGrothendieck.map α).map ⟨fb, ff⟩).fiber =
      ((CoGrothendieck.map α).map ⟨fb, gf⟩).fiber ≫ eqToHom rfl :=
    Pseudofunctor.CoGrothendieck.Hom.congr h
  rw [eqToHom_refl, Category.comp_id] at hfib
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change ff = gf ≫ eqToHom rfl
  rw [eqToHom_refl, Category.comp_id]
  have hiso : IsIso
      ((α.naturality fb.op.toLoc).hom.toNatTrans.app Y.fiber) := by
    refine ⟨(α.naturality fb.op.toLoc).inv.toNatTrans.app Y.fiber,
      ?_, ?_⟩ <;> simp [← Cat.Hom₂.comp_app]
  refine (hα X.base).map_injective ?_
  dsimp only [Pseudofunctor.CoGrothendieck.map] at hfib
  exact (cancel_mono _).mp hfib
/-- **Faithfulness descends from a presentation to a stackification.**  Let `I` be a fully
faithful 1-morphism into a stack `p` every object of whose fibres lies, over the members of a
covering sieve, in the essential image of `I`, and let `F` be a 1-morphism of stacks out of `p`.
If `I ⋙ F` is faithful then so is `F`: over the members of a covering sieve the fibre hom-sets of
`p` are those of the presentation, where `I ⋙ F` is injective and `I` bijective, so `F` is
injective on fibre hom-sets over a covering. -/
private theorem faithful_of_locally_essImage
    {D : Type u1} [Category.{v1} D]
    {A₀ : Type u2} {A₁ : Type u3} {A₂ : Type u4}
    [Category.{w1} A₀] [Category.{w1} A₁] [Category.{w1} A₂]
    {p₀ : A₀ ⥤ D} {p : A₁ ⥤ D} {q : A₂ ⥤ D} [p.IsFibered] [q.IsFibered]
    (I : A₀ ⥤ A₁) (hI : I ⋙ p = p₀) (hi : I.FullyFaithful)
    {F : A₁ ⥤ A₂} (hF : p.IsFibredOneMorphism q F) (hIF : (I ⋙ F).Faithful)
    (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids)
    (J : GrothendieckTopology D) (hps : p.IsStack J) (hqs : q.IsStack J)
    (hlocal : ∀ U (x : p.Fiber U), ∃ R ∈ J U, ∀ {V} (f : V ⟶ U), R f →
      (fiberFunctorOfCompEq hI V).essImage (pullbackFiber p x f)) :
    F.Faithful := by
  apply faithful_of_locally_injective hF hp hq J hps hqs
  intro U x y
  obtain ⟨R₁, hR₁, hx⟩ := hlocal U x
  obtain ⟨R₂, hR₂, hy⟩ := hlocal U y
  refine ⟨R₁ ⊓ R₂, J.intersection_covering hR₁ hR₂, ?_⟩
  intro V f hf
  obtain ⟨a, ⟨ea⟩⟩ := hx f hf.1
  obtain ⟨b, ⟨eb⟩⟩ := hy f hf.2
  let If := fiberFunctorOfCompEq hI V
  let Ff := fiberFunctorOfCompEq hF.comp_eq V
  have : I.Full := hi.full
  have : I.Faithful := hi.faithful
  have : (I ⋙ F).Faithful := hIF
  have : If.Full := Fiber.full_mapOfComp hI V
  have : If.Faithful := Fiber.faithful_mapOfComp hI V
  have hw : (I ⋙ F) ⋙ q = p₀ := by rw [Functor.assoc, hF.comp_eq, hI]
  have : (If ⋙ Ff).Faithful := Fiber.faithful_mapOfComp hw V
  apply map_injective_of_iso Ff ea.symm eb.symm
  exact (Function.Injective.of_comp_iff' _
    ((FullyFaithful.ofFullyFaithful If).map_bijective a b)).1
    (Functor.map_injective (F := If ⋙ Ff) (X := a) (Y := b))

end Faithful

section QuotientFaithful

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS}

open CategoryTheory.Functor CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans


theorem evaluation_faithful
    {G H : GroupoidInAlgebraicSpaces C S hS A} (φ : GroupoidInAlgebraicSpaces.Hom G H)
    (hp : IsPullback φ.toGroupoidHom.mapArrows G.source.hom H.source.hom
      φ.toGroupoidHom.mapObjects) (T : (BigFppfOver C S hS)ᵒᵖ) :
    (φ.toGroupoidHom.evaluation T).Faithful := by
  let g := G.toGroupoidInFunctors
  let h := H.toGroupoidInFunctors
  constructor
  intro x y f k hfk
  apply (g.evaluationArrowEquiv T x y).injective
  apply Subtype.ext
  let a := g.evaluationArrowEquiv T x y f
  let b := g.evaluationArrowEquiv T x y k
  have he := congrArg (fun l => (h.evaluationArrowEquiv T
    ((φ.toGroupoidHom.evaluation T).obj x)
    ((φ.toGroupoidHom.evaluation T).obj y) l).val) hfk
  rw [Deformation.GroupoidInFunctors.Hom.evaluation_map_arrow,
    Deformation.GroupoidInFunctors.Hom.evaluation_map_arrow] at he
  let η := yonedaEquiv (X := T.unop) (F := g.arrows)
  apply η.symm.injective
  apply hp.hom_ext
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp,yonedaEquiv_comp]
    simpa [η] using he
  · change η.symm a.val ≫ g.source = η.symm b.val ≫ g.source
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp,yonedaEquiv_comp]
    simpa [η] using a.property.1.trans b.property.1.symm

theorem quotient_faithful
    {G H : GroupoidInAlgebraicSpaces C S hS A} (φ : GroupoidInAlgebraicSpaces.Hom G H)
    (hp : IsPullback φ.toGroupoidHom.mapArrows G.source.hom H.source.hom
      φ.toGroupoidHom.mapObjects) :
    (quotientStackMap φ).toFunctor.Faithful := by
  have hev := evaluation_faithful φ hp
  let E := quotientPrestackEquivalence G
  let F := (quotientStackMap φ).toFunctor
  have hP : (quotientPointwiseMap φ).toFunctor.Faithful :=
    cogrothendieckMapFaithful (quotientPointwiseMapData φ).val (fun T => by
      rw [(quotientPointwiseMapData φ).property.1]
      exact hev (op T))
  have hK : (pointwiseToQuotientStack H).Faithful :=
    ((quotientPrestackEquivalence H).fullyFaithfulFunctor.comp
      (fullyFaithfulToQuotientStack H)).faithful
  have hPK : ((BasedNatTrans.forgetful
      (presheafOfGroupoids (evaluationGroupoidFunctor G.toGroupoidInFunctors))
      (quotientStack H)).obj
      (BasedFunctor.comp (quotientPointwiseMap φ) (pointwiseToQuotientStackBased H))).Faithful :=
    Faithful.comp (F := (quotientPointwiseMap φ).toFunctor)
      (G := pointwiseToQuotientStack H)
  have hIF : (pointwiseToQuotientStack G ⋙ F).Faithful :=
    Faithful.of_iso ((BasedNatTrans.forgetful _ _).mapIso (quotientStackMap_commutes φ))
  have hIF2 : ((E.functor ⋙ toQuotientStack G) ⋙ F).Faithful := hIF
  have hIF3 : (E.functor ⋙ (toQuotientStack G ⋙ F)).Faithful :=
    Faithful.of_iso (Functor.associator E.functor (toQuotientStack G) F)
  have hinv : E.inverse.Faithful := E.symm.fullyFaithfulFunctor.faithful
  have h1 : (E.inverse ⋙ (E.functor ⋙ (toQuotientStack G ⋙ F))).Faithful :=
    Faithful.comp (F := E.inverse) (G := E.functor ⋙ (toQuotientStack G ⋙ F))
  have hEF : (toQuotientStack G ⋙ F).Faithful :=
    Faithful.of_iso ((Functor.associator E.inverse E.functor _).symm ≪≫
      isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)
  exact faithful_of_locally_essImage (toQuotientStack G)
    (isFibredOneMorphism_toQuotientStack G).comp_eq
    (fullyFaithfulToQuotientStack G)
    (IsFibredOneMorphism.of_isFiberedInGroupoids
      (isFiberedInGroupoids_quotientStack H) (quotientStackMap φ).w)
    hEF (isFiberedInGroupoids_quotientStack G) (isFiberedInGroupoids_quotientStack H)
    (BigFppfOver.topology C S hS)
    (isStack_quotientStack G) (isStack_quotientStack H)
    (fun T x => by
      obtain ⟨R, hR, h⟩ := essImage_toQuotientStack G T x
      exact ⟨R, hR, fun f hf => h hf⟩)
end QuotientFaithful
end NcCubic.Paper.RelativeScheme
