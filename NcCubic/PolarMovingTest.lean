/- Detection of preservation of the brackets over arbitrary local
complex algebras. Localize each affine test at a maximal ideal, then
localize the base at its inverse image. The first localization extends
the given test biderivation, and the second acts by constants. -/
module
public import NcCubic.PolarMovingEtale
public import NcCubic.PolarMovingExtend
public import NcCubic.PolarMovingLift
public import Mathlib.RingTheory.LocalProperties.Submodule

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL JacobiEquations
open SchemeAut (over chartι Restriction)
open RelativePGL.LinearChange (Pushes)
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ B] (F G : Equation (n+1) A) (φ : over F ≅ over G)
    (P Q : Exterior (n+1) A)

theorem lift_test [Algebra A B] (S : Submonoid A) [IsLocalization S B]
    (h : Pushes (F.base (algebraMap A B)) (G.base (algebraMap A B))
      (baseIso F G (algebraMap A B) φ)
      ((F.base (algebraMap A B)).bivector (tensorBase (algebraMap A B) P))
      ((G.base (algebraMap A B)).bivector (tensorBase (algebraMap A B) Q)))
    (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
    (he : Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j)
    (k : B →+* R) (hk : k.comp (algebraMap A B) = s.comp (algebraMap A (F.Chart i)))
    (D : Restriction ((F.bivector P).bracket i) s) (x y : G.Chart j) :
    D.op (t x) (t y) = t (((G.bivector Q).bracket j).op x y) := by
  let e := algebraMap A B
  obtain ⟨u,hu,hu'⟩ := lift_chart F e i s k hk
  obtain ⟨v,hv,hv'⟩ := lift_chart G e j t k
    (hk.trans (RingHom.ext (chart_constant F G i j s t φ he)))
  have hg := lift_graph F G e φ i j s t u v hu hv (hu'.trans hv'.symm) he
  have ha := h i j u v hg (extendRestriction F P D S u hu)
    (G.baseChart e j x) (G.baseChart e j y)
  have hb := ha.trans (congrArg v (G.values_base e Q j x y).symm)
  rw [← hv]
  exact hb

/-- It suffices to test the equality on the localizations of the base
at prime ideals, retaining the entire local ring. -/
theorem pushes_of_primes
    (h : ∀ (p : Ideal A) [p.IsPrime], let e := algebraMap A (Localization.AtPrime p)
      Pushes (F.base e) (G.base e) (baseIso F G e φ)
        ((F.base e).bivector (tensorBase e P)) ((G.base e).bivector (tensorBase e Q))) :
    Pushes F G φ (F.bivector P) (G.bivector Q) := by
  intro i j R _ s t he D x y
  apply Module.eq_of_localization_maximal (fun p _ => Localization.AtPrime p)
    (fun p _ => Algebra.linearMap R (Localization.AtPrime p))
  intro p _
  let L := Localization.AtPrime p
  let : Algebra.FormallyEtale R L := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  obtain ⟨D',hD'⟩ := D.further L
  let f := s.comp (algebraMap A (F.Chart i))
  let q := p.comap f
  let k := Localization.localRingHom q p f rfl
  let r := algebraMap R L
  have hk : k.comp (algebraMap A (Localization.AtPrime q)) =
      (r.comp s).comp (algebraMap A (F.Chart i)) :=
    RingHom.ext (Localization.localRingHom_to_map q p f rfl)
  exact (hD' _ _).symm.trans (lift_test F G φ P Q q.primeCompl (h q) i j
    (r.comp s) (r.comp t) (restrict_graph F G φ i j s t he r) k hk D' x y)

theorem pushes_iff_local (X Y : Representative (n+1) A)
    (φ : over X.equation ≅ over Y.equation) :
    Pushes X.equation Y.equation φ
      (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor) ↔
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
        Pushes (X.base f.toRingHom).equation (Y.base f.toRingHom).equation
          (baseIso X.equation Y.equation f.toRingHom φ)
          ((X.base f.toRingHom).equation.bivector (X.base f.toRingHom).tensor)
          ((Y.base f.toRingHom).equation.bivector (Y.base f.toRingHom).tensor) := by
  constructor
  · intro h B _ _ _ f
    exact pushes_base _ _ f.toRingHom _ _ _ h
  intro h
  apply pushes_of_primes
  intro p _
  exact h _ (IsScalarTower.toAlgHom ℂ A (Localization.AtPrime p))

end NcCubic.Paper.Moving
