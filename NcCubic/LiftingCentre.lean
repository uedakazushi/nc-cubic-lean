/- The vanishing condition uses the actual ideal sheaf of the centre on X,
in the pullback of the standard X_j^d trivialization. -/
module
public import NcCubic.LiftingChart
public import NcCubic.LiftingJets

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData Geometry.ProjectiveCoordinateDerivatives
set_option maxHeartbeats 650000

variable {X : Scheme.{0}} {K I : X.IdealSheafData} (h : K ≤ I)
    (U : X.affineOpens)

abbrev preaff (K : X.IdealSheafData) (U : X.affineOpens) : K.subscheme.affineOpens :=
  ⟨_, U.2.preimage K.subschemeι⟩

theorem ker_app_comp {Z Y : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) [QuasiCompact f]
    [IsAffineHom g] :
    Ideal.comap (g.app U.1).hom (f.ker.ideal ⟨_, U.2.preimage g⟩) =
      (f ≫ g).ker.ideal U := by
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  rfl

theorem included_ker :
    Ideal.comap (K.subschemeι.app U.1).hom ((inclusion h).ker.ideal (preaff K U)) =
      I.ideal U := by
  refine (ker_app_comp U (inclusion h) K.subschemeι).trans ?_
  rw [inclusion_subschemeι,ker_subschemeι]

theorem included_power (r : ℕ) :
    Ideal.map (K.subschemeι.app U.1).hom ((I.ideal U)^r) =
      ((inclusion h).ker^r).ideal (preaff K U) := by
  rw [Ideal.map_pow,← included_ker h U,Ideal.map_comap_of_surjective _
    (K.subschemeι_app_surjective U)]
  rfl

variable {n d : ℕ} {J : (P n).IdealSheafData} {F : A0 n d}
    (hi : Inside J F)

abbrev onX (F : A0 n d) := (Scheme.Modules.pullback (Xeq F).subschemeι).obj (line n d)

def pulled (j : Fin (n+1)) : Γ(onX F,(preaff (Xeq F) (aff j)).1) :=
  (unitMap F).app (coordinateOpen j) (generator d j le_rfl)

def partX (j : Fin (n+1)) (s : B0 F) : Γ(onX F,(preaff (Xeq F) (aff j)).1) :=
  (onDivisor (line n d) F).presheaf.map (homOfLE le_top).op s

def OnPower (r : ℕ) (s : B0 F) : Prop :=
  ∀ j : Fin (n+1), ∃ a ∈ ((inclusion hi).ker^r).ideal (preaff (Xeq F) (aff j)),
      a • pulled (F := F) j = partX j s

theorem pulled_smul (j : Fin (n+1)) (a : Γ(P n,coordinateOpen j)) :
    (Xeq F).subschemeι.app (coordinateOpen j) a • pulled (F := F) j =
      (unitMap F).app (coordinateOpen j) (a • generator d j le_rfl) :=
  (Scheme.Modules.Hom.app_smul (unitMap F) a (generator d j le_rfl)).symm

theorem along_iff_onPower (r : ℕ) (s : B0 F) : Along J F r s ↔ OnPower hi r s := by
  unfold Inside at hi
  constructor
  · intro hs j
    obtain ⟨a,ha,he⟩ := hs j
    refine ⟨(Xeq F).subschemeι.app _ a,?_,(pulled_smul j a).trans he⟩
    rw [← included_power hi (aff j) r]
    exact Ideal.mem_map_of_mem _ ha
  · intro hs j
    obtain ⟨b,hb,he⟩ := hs j
    rw [← included_power hi (aff j) r] at hb
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      ((Xeq F).subschemeι_app_surjective (aff j))).mp hb
    exact ⟨a,ha,(pulled_smul j a).symm.trans he⟩

end NcCubic.Paper.Lifting
