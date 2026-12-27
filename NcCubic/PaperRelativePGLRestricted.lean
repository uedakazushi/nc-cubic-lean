/- Restriction of a trivialized bundle along an arbitrary base change
whose image lies in the trivializing open. -/
module
public import NcCubic.PaperRelativePGLTrivialization

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
variable {X Y Z : Scheme.{0}}

theorem restricted {p : X ⟶ Y} {i : Z ⟶ Y} {T : Y.Opens} {W : Z.Opens}
    (hW : W ≤ i ⁻¹ᵁ T) :
    ∃ j : (pullback.snd p i ⁻¹ᵁ W).toScheme ⟶ (p ⁻¹ᵁ T).toScheme,
    ∃ l : W.toScheme ⟶ T.toScheme, l ≫ T.ι = W.ι ≫ i ∧
      IsPullback j (pullback.snd p i ∣_ W) (p ∣_ T) l := by
  let r := pullback.snd p i
  let b := (r ⁻¹ᵁ W).ι ≫ pullback.fst p i
  have sq : IsPullback b (r ∣_ W) p (W.ι ≫ i) :=
    (isPullback_morphismRestrict r W).flip.paste_horiz (.of_hasPullback p i)
  have hi : Set.range (W.ι ≫ i) ⊆ Set.range T.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact hW z.property
  let l := IsOpenImmersion.lift T.ι (W.ι ≫ i) hi
  have hl : l ≫ T.ι = W.ι ≫ i := IsOpenImmersion.lift_fac _ _ _
  let s := (isPullback_morphismRestrict p T).flip
  have e : b ≫ p = ((r ∣_ W) ≫ l) ≫ T.ι := by rw [Category.assoc (r ∣_ W),hl,sq.w]
  let j := s.lift b ((r ∣_ W) ≫ l) e
  have hj : j ≫ (p ⁻¹ᵁ T).ι = b := s.lift_fst _ _ _
  have hj' : j ≫ (p ∣_ T) = (r ∣_ W) ≫ l := s.lift_snd _ _ _
  refine ⟨j,l,hl,IsPullback.of_right ?_ hj' s⟩
  rw [hl,hj]
  exact sq

namespace Framing
variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) (c : CoordinatesLaw D)
include c

theorem change_trivialization {i : Z ⟶ V.left} {W : Z.Opens} (d : Family.Coeff N)
    (hW : W ≤ i ⁻¹ᵁ D.chart d) :
    ∃ w : (pullback.snd p.left i ⁻¹ᵁ W).toScheme ⟶ units.left,
      IsPullback w (pullback.snd p.left i ∣_ W) units.hom (W.ι ≫ i ≫ V.hom) := by
  obtain ⟨j,l,hl,hj⟩ := restricted (p := p.left) hW
  have h := hj.paste_horiz (D.trivialization c d)
  refine ⟨j ≫ (D.weight c d).left,?_⟩
  rw [← Category.assoc W.ι,← hl,Category.assoc]
  exact h

end Framing
end NcCubic.Paper.RelativePGL
