/- Coefficients of a twisted global section in the local frames of
the Serre twisting sheaf and their transition on double overlaps. -/
module

public import NcCubic.PaperVanishingFrame
public import NcCubic.PaperVanishingTensorSection
public import NcCubic.PaperVanishingOverlap

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite

theorem restrict_again {X : Scheme.{0}} (M : X.Modules)
    {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(M,U)) :
    restrict M h' (restrict M h s) = restrict M (h'.trans h) s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp
    (homOfLE h).op (homOfLE h').op) s).symm

namespace Variety
variable {r n : ℕ} (Z : Variety r n) (t : ℤ) (M : Z.scheme.Modules)

abbrev twisted : Z.scheme.Modules := tensor M (Z.line t)

def Glued (s : ∀ a, Γ(M,Z.U a)) : Prop :=
  ∀ a b : Idx r,
    res (Z.left a b) (Z.ratio a b) ^ (-t).toNat • restrict M (Z.left a b) (s a) =
      res (Z.left a b) (Z.ratio a b) ^ t.toNat • restrict M (Z.right a b) (s b)

theorem twisted_zero
    (hb : ∀ (a : Idx r) (W : Z.scheme.Opens) (ha : W ≤ Z.U a),
      Function.Bijective (fun u : Γ(M,W) => tmul M (Z.line t) u (Z.frame t a ha)))
    (hz : ∀ s : ∀ a, Γ(M,Z.U a), Z.Glued t M s → ∀ a, s a = 0)
    (w : Γ(Z.twisted t M,⊤)) : w = 0 := by
  choose s hs using fun a => (hb a (Z.U a) le_rfl).surjective
    (restrict (Z.twisted t M) le_top w)
  change ∀ a, tmul M (Z.line t) (s a) (Z.frame t a le_rfl) =
    restrict (Z.twisted t M) le_top w at hs
  have hc (a : Idx r) (W : Z.scheme.Opens) (ha : W ≤ Z.U a) :
      tmul M (Z.line t) (restrict M ha (s a)) (Z.frame t a ha) =
        restrict (Z.twisted t M) le_top w := by
    have he := tmul_res M (Z.line t) ha (s a) (Z.frame t a le_rfl)
    rw [hs] at he
    exact he.symm.trans (restrict_again _ _ _ _)
  have hg : Z.Glued t M s := by
    intro a b
    exact compare_frames M (Z.line t) _ _ (hb a _ (Z.left a b)).injective _ _
      (Z.frame_change t a b (Z.left a b) (Z.right a b))
      _ _ ((hc a _ (Z.left a b)).trans (hc b _ (Z.right a b)).symm)
  let F : TopCat.Sheaf Ab Z.scheme := ⟨(Z.twisted t M).presheaf,(Z.twisted t M).isSheaf⟩
  apply F.eq_of_locally_eq' Z.U ⊤ (fun _ => homOfLE le_top) Z.cover.ge
  intro a
  have he := hs a
  rw [hz s hg a,tmul_zero] at he
  exact he.symm.trans (map_zero _).symm

end Variety
end NcCubic.Paper.LowTwist
