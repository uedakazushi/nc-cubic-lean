/- The representation commutes with arbitrary maps of base rings on
every chart and on all functions, and is independent of the chosen
generator of the tautological line. -/
module
public import NcCubic.PaperFamilyLinear

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial JacobiEquations
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]
  (F : Equation N A) (G : Equation N B) (f : A →+* B)

def chartMap (hf : G.form ∣ map f F.form) (i : Fin N) : F.Chart i →+* G.Chart i :=
  Ideal.Quotient.lift _ ((G.chart i).comp (map f)) (fun _ hx =>
    RingHom.mem_ker.mp (chartIdeal_le_ker (F := F) (i := i) ((G.chart i).comp (map f))
      (G.chart_eq_zero_of_dvd i hf)
      (by simp only [RingHom.comp_apply,map_X,G.chart_self]) hx))

theorem chartMap_chart (hf : G.form ∣ map f F.form) (i : Fin N) (p : Form N A) :
    F.chartMap G f hf i (F.chart i p) = G.chart i (map f p) := rfl

theorem scale_dvd (u : Aˣ) : (F.scale u).form ∣ map (RingHom.id A) F.form := by
  rw [MvPolynomial.map_id]
  refine ⟨C (↑u⁻¹ : A),?_⟩
  change F.form = C (u : A) * F.form * _
  rw [mul_right_comm,← map_mul,Units.mul_inv,map_one,one_mul]

def scaleChart (u : Aˣ) (i : Fin N) : F.Chart i ≃+* (F.scale u).Chart i :=
  Ideal.quotEquivOfEq (by
    unfold chartIdeal
    have hs : Ideal.span {(F.scale u).form} = Ideal.span {F.form} := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
        exact dvd_mul_left _ _
      · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
        simpa only [MvPolynomial.map_id,RingHom.id_apply] using F.scale_dvd u
    rw [Ideal.span_insert,Ideal.span_insert,hs])

theorem scaleChart_chart (u : Aˣ) (i : Fin N) (p : Form N A) :
    F.scaleChart u i (F.chart i p) = (F.scale u).chart i p := by
  rw [scaleChart,chart,Ideal.quotEquivOfEq_mk]
  rfl

def baseChart (i : Fin N) : F.Chart i →+* (F.base f).Chart i := F.chartMap _ f dvd_rfl i

theorem baseChart_chart (i : Fin N) (p : Form N A) :
    F.baseChart f i (F.chart i p) = (F.base f).chart i (map f p) := rfl

theorem output_base (P : Exterior N A) (i j k : Fin N) :
    (F.base f).output (tensorBase f P) i j k = map f (F.output P i j k) := by
  simp only [output,eulerWedge2,contract,base,contraction_base,map_add,map_sub,map_mul,map_X]

theorem output_scale (u : Aˣ) (P : Exterior N A) :
    (F.scale u).output ((↑u⁻¹ : A) • P) = F.output P := by
  rw [output,contract,scale]
  simp only [contraction_scale]
  rfl

variable [Algebra ℂ A]

theorem values_scale (u : Aˣ) (P : Exterior N A) (i : Fin N) (x y : F.Chart i) :
    F.scaleChart u i ((F.bivector P).values i x y) =
      ((F.scale u).bivector ((↑u⁻¹ : A) • P)).values i
        (F.scaleChart u i x) (F.scaleChart u i y) := by
  obtain ⟨p,rfl⟩ := F.chart_surjective i x
  obtain ⟨q,rfl⟩ := F.chart_surjective i y
  simp only [scaleChart_chart,values_formula,output_scale,pairing,direction,map_sum,map_mul]

theorem values_base [Algebra ℂ B] (P : Exterior N A) (i : Fin N) (x y : F.Chart i) :
    F.baseChart f i ((F.bivector P).values i x y) =
      ((F.base f).bivector (tensorBase f P)).values i (F.baseChart f i x) (F.baseChart f i y) := by
  obtain ⟨p,rfl⟩ := F.chart_surjective i x
  obtain ⟨q,rfl⟩ := F.chart_surjective i y
  simp only [baseChart_chart,values_formula,output_base,pairing,direction,map_sum,map_mul,pderiv_map]

end NcCubic.Paper.Family.Equation
