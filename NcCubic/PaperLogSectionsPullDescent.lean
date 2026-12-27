/- A comparison on a scheme is obtained by descent along a
retraction. The formula is calculated on sections via the pullback
unit identities. -/
module
public import NcCubic.PaperLogSectionsPullSection
public import StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Unit

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open CategoryTheory AlgebraicGeometry Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Pullback
variable {X Y : Scheme.{0}} (i : X ⟶ Y) {A B : Y.Modules} {C D : X.Modules}

open Stacks.AlgebraicGeometry.PullbackUnit
variable {W : Scheme.{0}} (q : X ⟶ W) (j : W ⟶ Y) (k : W ⟶ X)
    (h : q ≫ j = i) (r : q ≫ k = 𝟙 X)
    (φ : (Scheme.Modules.pullback j).obj A ≅ (Scheme.Modules.pullback k).obj C)

def descend :
    (Scheme.Modules.pullback i).obj A ≅ C :=
  (Scheme.Modules.pullbackCongr h).symm.app A ≪≫
  ((Scheme.Modules.pullbackComp q j).app A).symm ≪≫
  (Scheme.Modules.pullback q).mapIso φ ≪≫
  (Scheme.Modules.pullbackComp q k).app C ≪≫
  (Scheme.Modules.pullbackCongr r).app C ≪≫
  (Scheme.Modules.pullbackId X).app C

theorem descend_apply (s : Γ(A,⊤)) (t : Γ(C,⊤))
    (hφ : sectionMap j φ.hom ⊤ s = pullbackSection k C t) :
    sectionMap i (descend i q j k h r φ).hom ⊤ s = t := by
  change ((Scheme.Modules.pullbackId X).hom.app C).val.app (op ⊤)
    (((Scheme.Modules.pullbackCongr r).hom.app C).val.app (op ⊤)
      (((Scheme.Modules.pullbackComp q k).hom.app C).val.app (op ⊤)
        (((Scheme.Modules.pullback q).map φ.hom).val.app (op ⊤)
          (((Scheme.Modules.pullbackComp q j).inv.app A).val.app (op ⊤)
            (((Scheme.Modules.pullbackCongr h).inv.app A).val.app (op ⊤)
              (pullbackSection i A s)))))) = t
  rw [pullbackCongr_inv_pullbackSection,pullbackComp_inv_pullbackSection,
    pullback_map_pullbackSection]
  change φ.hom.val.app (op ⊤) (pullbackSection j A s) = _ at hφ
  rw [hφ,pullbackComp_hom_pullbackSection,pullbackCongr_hom_pullbackSection,
    pullbackId_hom_pullbackSection]

end Pullback

end NcCubic.Paper.Log.Sections
