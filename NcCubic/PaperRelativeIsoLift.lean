/- The map of one smooth complex cubic to another has a global
homogeneous lift on the cone. The rank-one splitting argument uses
only the equation of the source. -/
module
public import NcCubic.PolarComponents
public import NcCubic.PolarFactorMatrix
public import NcCubic.PaperRelativeIsoCharts

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open CanonicalHypersurface (embedding)
open Polar Polar.Formal
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable {n : ℕ} (F : Equation (n+1) ℂ) {G : Equation (n+1) ℂ} (φ : over F ≅ over G)

def Formula (p : Tuple (n+1)) : Prop :=
  ∀ (x : Vec (n+1)) (hx : x ≠ 0) (h : eval x F.form = 0) (hp : value p x ≠ 0),
    embedding G.form G.homogeneous (φ.hom.left (point F x hx h)) =
      ambientPoint (value p x) hp

structure Frame (p : Tuple (n+1)) : Prop where
  homogeneous : ∃ d : ℕ, 0 < d ∧ ∀ i, (p i).IsHomogeneous d
  nonzero : reduce F p ≠ 0
  formula : Formula F φ p

theorem frame_at (x : Vec (n+1)) (hx : x ≠ 0) (hf : eval x F.form = 0) :
    ∃ p, Frame F φ p ∧ value p x ≠ 0 := by
  obtain ⟨d,p,hd,hp,h0,he⟩ := local_coordinates F φ x hx hf
  exact ⟨p,⟨⟨d,hd,hp⟩,reduce_ne F hf h0,he⟩,h0⟩

theorem frame_exists (hN : 3 ≤ n+1) : ∃ p, Frame F φ p := by
  obtain ⟨x,hx,hf⟩ := cone_point F hN
  obtain ⟨p,hp,-⟩ := frame_at F φ x hx hf
  exact ⟨p,hp⟩

variable {F φ} {p q : Tuple (n+1)}

theorem Frame.parallel (hp : Frame F φ p) (hN : 3 ≤ n+1) (hq : Formula F φ q) :
    Parallel (reduce F p) (reduce F q) := by
  apply minor_test F hN
  intro x hf
  by_cases hz : value p x = 0
  · intro i j
    rw [hz]; simp
  by_cases hw : value q x = 0
  · intro i j
    rw [hw]; simp
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨d,hd,hh⟩ := hp.homogeneous
    exact hz (funext fun i => at_origin hd (hh i))
  exact cross ((hq x hx hf hw).symm.trans (hp.formula x hx hf hz))

theorem Frame.describes (hp : Frame F φ p) (hN : 3 ≤ n+1)
    (h : Parallel (reduce F p) (reduce F q)) : Formula F φ q := by
  have := domain F hN
  intro x hx hf hq
  obtain ⟨r,hr,hrx⟩ := frame_at F φ x hx hf
  have hpar := Parallel.trans hp.nonzero (hp.parallel hN hr.formula).symm h
  exact (hr.formula x hx hf hrx).trans
    (ambient_parallel hrx hq (hpar.map (evaluate F x hf)))

theorem Frame.germ_ne (hp : Frame F φ p) (hN : 3 ≤ n+1) : germ F p ≠ 0 := by
  have := domain F hN
  intro h
  apply hp.nonzero
  funext i
  apply inj F
  exact (congrFun h i).trans (map_zero _).symm

theorem Frame.globalize (hp : Frame F φ p) (hN : 3 ≤ n+1)
    (hd : (2 : ℕ∞) ≤ Module.depth (Local F) (m F) (Local F))
    {v : Fin (n+1) → Local F} (hv : FreeAway (m F) v) (h : Parallel (germ F p) v) :
    ∃ (d : ℕ) (q : Tuple (n+1)), (∀ i, (q i).IsHomogeneous d) ∧ Everywhere F q ∧
      Formula F φ q := by
  have := domain F hN
  obtain ⟨q,hq,hpq⟩ := clear_free F hv h
  obtain ⟨e,_,he⟩ := hp.homogeneous
  have hpiece (d : ℕ) := parallel_part F he hpq d
  obtain ⟨d,hdq⟩ := select_part (degrees q) (fun d => germ F (part q d))
    hd (hp.germ_ne hN) hq (hpq.map (B := Local F) (loc F))
    (fun d => (hpiece d).map (B := Local F) (loc F)) (sum_germ F q)
  exact ⟨d,part q d,part_homogeneous q d,
    everywhere_of_germ F (part_homogeneous q d) hdq,hp.describes hN (hpiece d)⟩

end

section
variable {n : ℕ} (F : Equation (n+1) ℂ) {G : Equation (n+1) ℂ} (φ : over F ≅ over G)

theorem finite_frames :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Tuple (n+1)), (∀ i, Frame F φ (p i)) ∧
      ∀ x : Vec (n+1), x ≠ 0 → eval x F.form = 0 → ∃ i a, eval x (p i a) ≠ 0 := by
  classical
  let U : Set (S (n+1)) := {f | ∃ p, Frame F φ p ∧ ∃ a, p a = f}
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := S (n+1)) U).mp (IsNoetherian.noetherian _)
  have h (i : t) : ∃ p, Frame F φ p ∧ ∃ a, p a = i.val := ht i.property
  choose p hp ha using h
  refine ⟨t,inferInstance,p,hp,?_⟩
  intro x hx hf
  by_contra! hz
  have hle : Ideal.span U ≤ RingHom.ker (eval x) := by
    change Ideal.span U = Ideal.span (t : Set (S (n+1))) at he
    rw [he]
    apply Ideal.span_le.mpr
    intro f hft
    obtain ⟨a,rfl'⟩ := ha ⟨f,hft⟩
    change p ⟨f,hft⟩ a = f at rfl'
    exact RingHom.mem_ker.mpr (rfl' ▸ hz ⟨f,hft⟩ a)
  obtain ⟨q,hq,hxq⟩ := frame_at F φ x hx hf
  apply hxq
  funext i
  exact hle (Ideal.subset_span (show q i ∈ U from ⟨q,hq,i,rfl⟩))

structure Atlas (ι : Type) (d : ℕ) (p : ι → Tuple (n+1)) : Prop where
  pos : 0 < d
  hom : ∀ i a, (p i a).IsHomogeneous d
  par : ∀ i j, Parallel (reduce F (p i)) (reduce F (p j))
  represents : ∀ i, Formula F φ (p i)
  cover : ∀ x : Vec (n+1), x ≠ 0 → eval x F.form = 0 → ∃ i a, eval x (p i a) ≠ 0

theorem uniform_frames (hN : 3 ≤ n+1) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ℕ) (p : ι → Tuple (n+1)), Atlas F φ ι d p := by
  classical
  obtain ⟨ι,f,p,hp,hc⟩ := finite_frames F φ
  choose e _ he using fun i => (hp i).homogeneous
  let d := Finset.univ.sup e + 1
  have hed (i) : e i ≤ d := Nat.le_succ_of_le (Finset.le_sup (f := e) (Finset.mem_univ i))
  let J := ι × Fin (n+1)
  let u (j : J) : S (n+1) := X j.2 ^ (d - e j.1)
  let q (j : J) : Tuple (n+1) := fun a => u j * p j.1 a
  have hq (j : J) : reduce F (q j) = Q F (u j) • reduce F (p j.1) := by
    funext a
    exact map_mul (Q F) _ _
  refine ⟨J,inferInstance,d,q,Nat.succ_pos _,?_,?_,?_,?_⟩
  · intro j a
    have h := ((isHomogeneous_X ℂ j.2).pow (d - e j.1)).mul (he j.1 a)
    simpa only [one_mul,mul_one,Nat.sub_add_cancel (hed j.1)] using h
  · intro i j
    rw [hq,hq]
    exact (((hp i.1).parallel hN (hp j.1).formula).symm.smul _).symm.smul _
  · intro j
    apply (hp j.1).describes hN
    rw [hq]
    exact ((hp j.1).parallel hN (hp j.1).formula).smul _
  · intro x hx hf
    obtain ⟨i,a,ha⟩ := hc x hx hf
    obtain ⟨b,hb⟩ := exists_ne x hx
    refine ⟨(i,b),a,?_⟩
    change eval x ((X b)^(d-e i) * p i a) ≠ 0
    rw [map_mul,map_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ hb) ha

end

section
variable {n d : ℕ} {F : Equation (n+1) ℂ} {G : Equation (n+1) ℂ} {φ : over F ≅ over G}
variable {ι : Type} {p : ι → Tuple (n+1)}

namespace Atlas
variable (hp : Atlas F φ ι d p)
include hp

theorem minors : RankOne (fun i j => Q F (table p i j)) :=
  fun i j k l => hp.par j.1 l.1 i.2 k.2

theorem diagonal :
    vertex F ≤ (entries (fun i => Q F (table p i i))).radical := by
  apply (radical_iff F _).mpr
  intro x hx hf
  obtain ⟨i,a,ha⟩ := hp.cover x hx hf
  exact ⟨_,entry _ (i,a),ha⟩

theorem generator (hN : 3 ≤ n+1) (hs : Splits F (table p)) {q : Tuple (n+1)}
    (hq : Frame F φ q) :
    ∃ v, FreeAway (m F) v ∧ Parallel (germ F q) v := by
  have := domain F hN
  change ∃ r s : ι × Fin (n+1) → Cone F, ∀ i j, Q F (table p i j) = r i * s j at hs
  obtain ⟨r,s,he⟩ := hs
  obtain ⟨x,hx,hf⟩ := cone_point F hN
  obtain ⟨i,a,ha⟩ := hp.cover x hx hf
  let v : Fin (n+1) → Cone F := fun b => r (i,b)
  have hv (j : ι) (b c : Fin (n+1)) : Q F (p j b) = v b * s (j,c) :=
    he (i,b) (j,c)
  have hz : Q F (p i a) ≠ 0 := by
    intro h
    exact ha ((congrArg (evaluate F x hf) h).trans (map_zero _))
  rw [hv i a a] at hz
  have hs' : s (i,a) ≠ 0 := right_ne_zero_of_mul hz
  have hle : entries (fun j => Q F (table p j j)) ≤ entries v := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨j,b⟩,rfl⟩
    change Q F (p j b) ∈ entries v
    rw [hv j b b]
    exact Ideal.mul_mem_right _ _ (entry v b)
  have hV : FreeAway (vertex F) v := hp.diagonal.trans (Ideal.radical_mono hle)
  have hpar : Parallel (reduce F q) v := by
    have h := hq.parallel hN (hp.represents i)
    intro b c
    have e := h b c
    change Q F (q b) * Q F (p i c) = Q F (p i b) * Q F (q c) at e
    rw [hv i c a,hv i b a,← mul_assoc,mul_right_comm (v b)] at e
    exact mul_right_cancel₀ hs' e
  refine ⟨loc F ∘ v,?_,hpar.map (B := Local F) (loc F)⟩
  rw [free_iff]
  intro P hP hn
  exact (free_iff _).mp hV _ (hP.comap (loc F)) (localize_compl F hn)

end Atlas
end
end NcCubic.Paper.RelativeIso
