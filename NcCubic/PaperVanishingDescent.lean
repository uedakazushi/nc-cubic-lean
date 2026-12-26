/- Comparing tensor transitions on double overlaps with scaling on
the punctured cone. -/
module

public import NcCubic.PaperVanishingAtlas
public import NcCubic.PaperVanishingComparison
public import NcCubic.PaperVanishingGlued

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open AlgebraicGeometry
variable {r n p : ℕ} (Z : Variety r n) (t : ℤ)
    (E : Comparison Z.proj p)
    (s : ∀ a, Γ(differentialForms Z.proj p,Z.U a))

theorem glued_coherent (h : Z.Glued t (differentialForms Z.proj p) s) :
    Coherent t (Z := Z) (p := p) (fun a => E.equiv (Z.U a) (Z.affine a) (s a)) := by
  intro u a b ha hb
  obtain ⟨Q,hA,hB⟩ := compatible u a b ha hb
  have hQ := congrArg (E.atProbe (Z.affine_inter a b) Q) (h a b)
  rw [Comparison.atProbe_smul,Comparison.atProbe_smul,map_pow,map_pow,
    hA.ev,show (probe u a ha).ev (Z.ratio a b) = u.x.coord b / u.x.coord a from
      cEv_ratio u.x a ha b,
    E.atProbe_res (Z.affine a) (Z.affine_inter a b) (Z.left a b) _ Q hA,
    E.atProbe_res (Z.affine b) (Z.affine_inter a b) (Z.right a b) _ Q hB] at hQ
  exact transition t ha hb hQ

include E in
theorem glued_zero (hp : 0 < p) (hn : p < n) (ht : t ≤ p)
    (h : Z.Glued t (differentialForms Z.proj p) s) (a : Idx r) : s a = 0 := by
  apply (E.equiv (Z.U a) (Z.affine a)).injective
  rw [map_zero]
  exact atlas_vanishing t _ hp hn ht (Z.glued_coherent t E s h) a

end NcCubic.Paper.LowTwist.Variety
