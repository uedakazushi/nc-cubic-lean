/- Compatible local tensor sections and sheaf gluing. The coefficients
in the Serre frames characterize the resulting global form uniquely. -/
module
public import NcCubic.PaperLogSectionsLocal
public import NcCubic.PaperLogSectionsFrame

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory LowTwist
open LowTwist.Variety (res)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Atlas
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a b : ι)
variable (f : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of ℂ))
    {p : ℕ} (t : ℕ) (d : Fin (p+1) → ℕ) (q : ∀ i, 𝒜 (d i))

abbrev bundle (p : ℕ) (t : ℕ) :=
  tensor (differentialForms f p) (line (𝒜 := 𝒜) t)

def coefficient : Γ(differentialForms f p,Z.U a) :=
  localForm f d (fun i => Z.read a (q i))

def piece : Γ(bundle f p t,Z.U a) :=
  tmul _ _ (Z.coefficient a f d q) (Z.frame a t le_rfl)

theorem coefficient_change :
    restrict (differentialForms f p) (Z.left a b) (Z.coefficient a f d q) =
      res (Z.left a b) (Z.ratio a b) ^ (∑ i, d i) •
        restrict (differentialForms f p) (Z.right a b) (Z.coefficient b f d q) := by
  rw [coefficient,coefficient,localForm_restrict,localForm_restrict]
  have h := Z.ratio_inverse a b (Z.left a b) (Z.right a b)
  have he : (fun i => res (Z.left a b) (Z.read a (q i))) =
      fun i => res (Z.left a b) (Z.ratio a b) ^ d i * res (Z.right a b) (Z.read b (q i)) :=
    funext fun i => Z.read_scale a b _ _ (q i)
  rw [he]
  exact localForm_scale _ _ _ (Z.affine_inter a b) _ _ h

theorem piece_agree (ht : ∑ i, d i = t) :
    restrict (bundle f p t) (Z.left a b) (Z.piece a f t d q) =
      restrict (bundle f p t) (Z.right a b) (Z.piece b f t d q) := by
  rw [piece,piece,tmul_res,tmul_res,Z.coefficient_change a b,ht,tmul_shift,
    generator_restrict,generator_restrict,Z.generator_change a b]

def Represents (s : Γ(bundle f p t,⊤)) : Prop :=
  ∀ a : ι, restrict (bundle f p t) (show Z.U a ≤ ⊤ from le_top) s =
    Z.piece a f t d q

theorem existsUnique_section (ht : ∑ i, d i = t) :
    ∃! s : Γ(bundle f p t,⊤), Z.Represents f t d q s := by
  let B : TopCat.Sheaf Ab (AlgebraicGeometry.Proj 𝒜) :=
    ⟨(bundle f p t).presheaf,(bundle f p t).isSheaf⟩
  exact B.existsUnique_gluing' Z.U ⊤ (fun _ => homOfLE le_top) Z.cover.ge
    (fun a => Z.piece a f t d q) (fun a b => Z.piece_agree a b f t d q ht)

theorem coefficient_unique {s : Γ(bundle f p t,⊤)} (hs : Z.Represents f t d q s)
    (c : Γ(differentialForms f p,Z.U a)) :
    restrict (bundle f p t) (show Z.U a ≤ ⊤ from le_top) s =
      tmul _ _ c (Z.frame a t le_rfl) ↔ c = Z.coefficient a f d q := by
  rw [hs a,piece]
  exact (Z.generator_bijection a t (show (t : ℤ) * ((1 : ℕ) : ℤ) = ↑t by simp)
    le_rfl (differentialForms f p)).injective.eq_iff.trans eq_comm

end Atlas

end NcCubic.Paper.Log.Sections
