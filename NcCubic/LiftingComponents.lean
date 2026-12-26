/- Componentwise constants, including their canonical extension across
every thickening. -/
module
public import NcCubic.LiftingSections
public import NcCubic.PaperZeroCIIntegral
public import StacksFrontier.Topology.Noetherian.LocallyConnected

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Opposite
open Geometry.AffineSmoothness TopologicalSpace
variable {X : Scheme}

theorem locally_connected (f : X ⟶ pt) [IsProper f] : LocallyConnectedSpace X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := ⟨⟩
  exact IsLocallyNoetherianSpace.locallyConnectedSpace _
    (isLocallyNoetherianSpace_of_noetherianSpace X)

theorem empty_ext {U : X.Opens} (h : ¬∃ x, x ∈ U) (a b : Γ(X,U)) : a = b :=
  X.sheaf.eq_of_locally_eq' (fun _ : Empty => U) U (fun _ => 𝟙 U)
    (fun x hx => False.elim (h ⟨x,hx⟩)) a b (fun i => nomatch i)

theorem inv_atOpen (U : X.Opens) (s : Γ(X,⊤)) :
    U.topIso.inv (atOpen U s) = U.ι.appTop s := by
  change res (show U.ι ''ᵁ ⊤ ≤ U from U.ι_image_top.le) (atOpen U s) = _
  rw [res_atOpen]
  rfl

variable [LocallyConnectedSpace X] (f : X ⟶ pt)

def piece (x : X) : X.Opens := ⟨connectedComponent x,isOpen_connectedComponent⟩

theorem piece_mem (x : X) : x ∈ piece x := mem_connectedComponent

theorem piece_cover : ⨆ x : X, piece x = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨x,piece_mem _⟩

theorem piece_closed (x : X) : IsClosedImmersion (piece x).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact isClosed_connectedComponent

theorem piece_connected (x : X) : ConnectedSpace (piece x).toScheme :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

def Piecewise (s : Γ(X,⊤)) : Prop :=
  ∀ x : X, ∃ c : ℂ, atOpen (piece x) s = coefficientMap f (piece x) c

theorem smooth_constants [IsProper f] [Smooth f] (s : Γ(X,⊤)) : Piecewise f s := by
  intro x
  let U := piece x
  let g := U.ι ≫ f
  have : IsClosedImmersion U.ι := piece_closed x
  have : IsProper g := inferInstanceAs (IsProper (U.ι ≫ f))
  have : Smooth g := inferInstanceAs (Smooth (U.ι ≫ f))
  have : ConnectedSpace U.toScheme := piece_connected x
  have : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace g
  have : IsIntegral U.toScheme := ResidualZero.integral_of_smooth_connected g
  obtain ⟨c,hc⟩ := (constant_functions g).surjective (U.ι.appTop s)
  refine ⟨c,?_⟩
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  change U.topIso.inv (atOpen U s) = U.topIso.inv (atOpen U (scalar f c))
  rw [inv_atOpen,inv_atOpen,← hc]
  rfl

theorem piece_eq {x y z : X} (h : z ∈ piece x ⊓ piece y) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hx : z ∈ connectedComponent x := h.1
  have hy : z ∈ connectedComponent y := h.2
  rw [ConnectedComponents.coe_eq_coe]
  exact (connectedComponent_eq hx).trans (connectedComponent_eq hy).symm

theorem constants (c : ConnectedComponents X → ℂ) :
    ∃! s : Γ(X,⊤), ∀ x : X, atOpen (piece x) s =
      coefficientMap f (piece x) (c (ConnectedComponents.mk x)) := by
  apply glue piece piece_cover
  intro x y
  rw [res_const,res_const]
  by_cases h : ∃ z, z ∈ piece x ⊓ piece y
  · obtain ⟨z,hz⟩ := h
    rw [piece_eq hz]
  · exact empty_ext h _ _

end NcCubic.Paper.Lifting
