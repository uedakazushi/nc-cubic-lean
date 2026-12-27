/- Homogeneous coordinates and their normalized first-order evaluations
on a projective scheme with a homogeneous polynomial presentation. -/
module
public import NcCubic.PaperLogSectionsPull
public import NcCubic.PaperLogDifferential
public import NcCubic.PaperVanishingProbe
public import NcCubic.PaperVanishingOverlap

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank TrivSqZeroExt LowTwist
open LowTwist.Variety (Jet pair coeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k m p : ℕ}

def jetPoly (x v : Space k m) : Poly k m →+* Jet where
  toFun g := pair (eval x g) (differential g x v)
  map_one' := by ext <;> simp [differential_apply]
  map_zero' := by ext <;> simp [differential_apply]
  map_add' _ _ := by ext <;> simp [differential_add]
  map_mul' _ _ := by
    ext
    · simp
    · simp [differential_mul,mul_comm,add_comm]

theorem jetPoly_X (x v : Space k m) (a : BlockIndex k m) :
    jetPoly x v (X a) = pair (x a) (v a) := by
  ext <;> simp [jetPoly,differential_X]

theorem jetPoly_C (x v : Space k m) (c : ℂ) :
    jetPoly x v (C c) = inl c := by
  ext <;> simp [jetPoly,differential_apply]

structure Model (k m : ℕ) {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] where
  proj : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of ℂ)
  π : Poly k m →+* A
  onto : Function.Surjective π
  homogeneous : ∀ {d : ℕ} {g : Poly k m}, g.IsHomogeneous d → π g ∈ 𝒜 d
  cover : ⨆ a, Proj.basicOpen 𝒜 (π (X a)) = ⊤
  constants : ℂ →+* 𝒜 0
  constant : ∀ c, π (C c) = (constants c).val
  over : proj = Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom constants)

namespace Model
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Y : Model k m 𝒜) (a : BlockIndex k m)
    (x : Space k m) (v : Fin p → Space k m)

abbrev atlas : Atlas 𝒜 (BlockIndex k m) :=
  ⟨fun j => Y.π (X j),fun j => Y.homogeneous (isHomogeneous_X ℂ j),Y.cover⟩

def polynomial {d : ℕ} {g : Poly k m} (hg : g.IsHomogeneous d) :
    𝒜 d := ⟨Y.π g,Y.homogeneous hg⟩

structure Test : Prop where
  chart : x a = 1
  direction : ∀ i, v i a = 0
  point : RingHom.ker Y.π ≤ RingHom.ker (eval x)
  tangent : ∀ i, RingHom.ker Y.π ≤ RingHom.ker (jetPoly x (v i))

variable {Y a x v} (h : Y.Test a x v)

namespace Test

def value : A →+* ℂ := Y.π.liftOfSurjective Y.onto ⟨eval x,h.point⟩

def jet (i : Fin p) : A →+* Jet :=
  Y.π.liftOfSurjective Y.onto ⟨jetPoly x (v i),h.tangent i⟩

theorem value_apply (g : Poly k m) : h.value (Y.π g) = eval x g :=
  RingHom.liftOfSurjective_comp_apply Y.π Y.onto ⟨_,h.point⟩ g

theorem jet_apply (i : Fin p) (g : Poly k m) :
    h.jet i (Y.π g) = pair (eval x g) (differential g x (v i)) :=
  RingHom.liftOfSurjective_comp_apply Y.π Y.onto ⟨_,h.tangent i⟩ g

theorem value_chart : h.value (Y.atlas.x a) = 1 := by
  change h.value (Y.π (X a)) = _
  rw [value_apply,eval_X,h.chart]

theorem jet_chart (i : Fin p) : h.jet i (Y.atlas.x a) = 1 := by
  change h.jet i (Y.π (X a)) = _
  rw [jet_apply,eval_X,h.chart,differential_X,h.direction]
  rfl

def probe : Probe (coeff Y.proj (Y.atlas.U a)) p where
  ev := Y.atlas.pull a h.value h.value_chart
  jet i := Y.atlas.pull a (h.jet i) (h.jet_chart i)
  coeff c := by
    rw [Atlas.pull_coeff _ _ _ _ _ Y.constants Y.over,← Y.constant,h.value_apply,eval_C]
  scalars i c := by
    rw [Atlas.pull_coeff _ _ _ _ _ Y.constants Y.over,← Y.constant,h.jet_apply]
    exact jetPoly_C _ _ _
  first i u := by
    obtain ⟨n,g,rfl⟩ := Y.atlas.read_surjective a u
    rw [Atlas.pull_read,Atlas.pull_read]
    obtain ⟨b,hb⟩ := Y.onto g.val
    rw [← hb,jet_apply,value_apply]
    rfl

theorem probe_ev {d : ℕ} {g : Poly k m} (hg : g.IsHomogeneous d) :
    h.probe.ev (Y.atlas.read a (Y.polynomial hg)) = eval x g :=
  (Y.atlas.pull_read a h.value h.value_chart (Y.polynomial hg)).trans (h.value_apply g)

theorem probe_jet {d : ℕ} {g : Poly k m} (hg : g.IsHomogeneous d) (i : Fin p) :
    (h.probe.jet i (Y.atlas.read a (Y.polynomial hg))).snd = differential g x (v i) :=
  congrArg TrivSqZeroExt.snd ((Y.atlas.pull_read a (h.jet i) (h.jet_chart i) (Y.polynomial hg)).trans
    (h.jet_apply i g))

end Test
end Model

end NcCubic.Paper.Log.Sections
