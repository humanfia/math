/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Interface.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Interface.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_quadratic_finite_greedy_cover.Interface

/-! Readable predicates shared with the original potential-completion interface.
These are definitions; no end theorem from o283 is assumed. -/

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

abbrev Trajectory := ((ℕ × (Fin 6→ ℝ):Type))

abbrev Incidence := ((Trajectory × ℝ:Type))

abbrev Plane := ((EuclideanSpace ℝ (Fin 2):Type))

abbrev Base := ((EuclideanSpace ℝ (Fin 3):Type))

abbrev ComplexBase := ((EuclideanSpace ℂ (Fin 3):Type))

abbrev Poly := ((MvPolynomial (Fin 4) ℝ:Type))

abbrev Observation := ((Base × ℤ:Type))

def AlgebraicExtension := (((fun (D:ℕ) (f:Base→ ℝ)=>∃(F:ComplexBase→ ℂ) (P:MvPolynomial (Fin 4) ℂ),P≠0∧P.totalDegree≤ D∧ContDiffOn ℂ ⊤ F (Metric.ball 0 4)∧(∀z∈Metric.ball (0:ComplexBase) 4,MvPolynomial.eval (Fin.snoc (fun i:Fin 3=> z i) (F z)) P=0)∧∀x∈Metric.ball (0:Base) 4,F (WithLp.toLp 2 (fun i:Fin 3=>(x i:ℂ)))=(f x:ℂ))))

def coordinateMap := (((fun (c:Fin 3→ ℝ) (M:Matrix (Fin 3) (Fin 3) ℝ) (B:ℝ) (x:Fin 4→ ℝ)=> ![c 0+∑ j:Fin 3,M 0 j*x j.castSucc,c 1+∑ j:Fin 3,M 1 j*x j.castSucc,c 2+∑ j:Fin 3,M 2 j*x j.castSucc,B*x 3])))

abbrev point := Submission.Obl.k4_quadratic_finite_greedy_cover.x

def MultilinearKakeya := ((((∀n:ℕ,2≤ n→ n≤ 4→ ∃C:ℝ,0< C∧∀r:ℝ,0< r→ ∀(N:Fin n→ ℕ) (a e:(i:Fin n)→ Fin (N i)→ EuclideanSpace ℝ (Fin n)) (w:(i:Fin n)→ Fin (N i)→ ℝ),(∀(i:Fin n) (k:Fin (N i)),‖e i k‖=1)→ (∀(i:Fin n) (k:Fin (N i)),0≤ w i k)→ MeasureTheory.lintegral MeasureTheory.volume (fun x:EuclideanSpace ℝ (Fin n)=> ENNReal.ofReal ((∑ T:((i:Fin n)→ Fin (N i)),|Matrix.det (Matrix.of fun i j:Fin n=> e i (T i) j)| *∏ i:Fin n,(w i (T i)*(Metric.thickening r (Set.range fun t:ℝ=> a i (T i)+t• e i (T i))).indicator (fun _=>(1:ℝ)) x))^((1:ℝ)/((n:ℝ)- 1))))≤ ENNReal.ofReal (C*r^n*∏ i:Fin n,(∑ k:Fin (N i),w i k)^((1:ℝ)/((n:ℝ)- 1)))))))

abbrev planarPoint := Submission.Obl.k4_quadratic_finite_greedy_cover.y

abbrev planarVelocity := Submission.Obl.k4_quadratic_finite_greedy_cover.v

abbrev delta := Submission.Obl.k4_quadratic_finite_greedy_cover.δ

abbrev observation := Submission.Obl.k4_quadratic_finite_greedy_cover.obs

abbrev Format := Submission.Obl.k4_quadratic_finite_greedy_cover.fmt

abbrev Chart := Submission.Obl.k4_quadratic_finite_greedy_cover.chart

abbrev Problem := Submission.Obl.k4_quadratic_finite_greedy_cover.prob

abbrev Path := Submission.Obl.k4_quadratic_finite_greedy_cover.path

def GeneralSystem := (((fun Nk L W ω ν E B Mi Di τ r₂ T₂ Ν aux Υ Τ=>∃(C₂:ℕ) (γ₂:Fin C₂→ Fin W) (j₂:Fin C₂→ Fin (2^T₂)) (c₂ u₂:Fin C₂→ Plane) (Q₂:Fin C₂→ Matrix (Fin 2) (Fin 2) ℝ) (R₂:Fin C₂→ Poly) (A₂:Fin C₂→ Set Trajectory) (F₂:Fin C₂→ Set Incidence) (lst₂:Fin W→ Observation→ Finset (Fin C₂)),(C₂:ℝ)≤ Nk^Mi∧(∀b b',b≠b'→ γ₂ b=γ₂ b'→ j₂ b=j₂ b'→ Disjoint (A₂ b) (A₂ b'))∧(∀γ₁ o,((lst₂ γ₁ o).card:ℝ)≤ Nk^τ)∧(∀b,Chart Nk Mi Di (Nk^τ) T₂ ((j₂ b:ℕ):ℝ) r₂ (B (γ₂ b)) (E (γ₂ b)) (c₂ b) (u₂ b) (Q₂ b) (R₂ b) (A₂ b) (F₂ b) (aux (γ₂ b) (j₂ b) (A₂ b) (F₂ b) (∀p∈F₂ b,b∈lst₂ (γ₂ b) (observation (B (γ₂ b)) (delta Nk L) p)))∧Ν (Q₂ b))∧Υ≤ ∑ b,ENNReal.ofReal (ω (γ₂ b))*Τ (γ₂ b) (F₂ b)):ℝ→ ℝ→ (W:ℕ)→ (Fin W→ ℝ)→ (Fin W→ MeasureTheory.Measure Trajectory)→ (Fin W→ Set Incidence)→ (Fin W→ ℝ)→ ℕ→ ℕ→ ℝ→ ℝ→ (T₂:ℕ)→ (Matrix (Fin 2) (Fin 2) ℝ→ Prop)→ (Fin W→Fin (2^T₂)→Set Trajectory→Set Incidence→Prop→Prop)→ENNReal→(Fin W→Set Incidence→ENNReal)→Prop))

abbrev Width := Submission.Obl.k4_quadratic_finite_greedy_cover.width

def Candidate := (((fun cc J D Nk L W ν B Mc d₁ ρ Ξ ε r T C lev γ j A H=>(fun (Nk L:ℝ) (W:ℕ) (ν:Fin W→ MeasureTheory.Measure Trajectory) (B:Fin W→ ℝ) (Mc:ℕ) (d₁ ρ Ξ ε:ℝ) (r:ℕ→ ℝ) (T:ℕ→ ℕ) (C:ℕ) (lev:Fin C→ ℕ) (γ:Fin C→ Fin W) (j:Fin C→ ℕ) (A:Fin C→ Set Trajectory) (H:Fin W→ Set Incidence)=>∃(b:Fin C) (ag:ℝ),Ξ≤ ag∧ag≤ 1/8∧r (lev b)+2*ag*L≤ L∧∃(R:Poly) (A':Set Trajectory),R.totalDegree≤ 2∧(∀e,|R.coeff e|≤ Nk^Mc)∧MeasurableSet A'∧A'⊆ A b∧(∀l∈A',∀t∈Set.Icc ((j b:ℝ)/(2:ℝ)^T (lev b)) (((j b:ℝ)+1)/(2:ℝ)^T (lev b)),|MvPolynomial.eval (point l t) R|≤ Nk^(ρ*Ξ*L+ε)*(fun N r:ℝ=>(2:ℝ)^(-(⌊r*Real.log N/Real.log 2⌋:ℤ))) Nk (r (lev b)+ag*L)∧|MvPolynomial.eval (point l t) (MvPolynomial.pderiv 3 R)|≤ Nk^(ρ*Ξ*L+ε)*B (γ b)∧|MvPolynomial.eval (point l t) (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 R))|≤ Nk^(ρ*Ξ*L+ε)*B (γ b)^2/(fun N r:ℝ=>(2:ℝ)^(-(⌊r*Real.log N/Real.log 2⌋:ℤ))) Nk (r (lev b)+ag*L))∧ENNReal.ofReal (Nk^(-((d₁*ag+ρ*Ξ)*L)- ε)/(2:ℝ)^T (lev b))*ν (γ b) (A b)≤ ((ν (γ b)).prod MeasureTheory.volume) {p| p∈H (γ b)∧p.1∈A'∧p.2∈Set.Icc ((j b:ℝ)/(2:ℝ)^T (lev b)) (((j b:ℝ)+1)/(2:ℝ)^T (lev b))∧B (γ b)/Nk^(ρ*Ξ*L+ε)≤|MvPolynomial.eval (point p.1 p.2) (MvPolynomial.pderiv 3 R)|}) Nk L W ν B Mc d₁ ρ Ξ ε r T C lev γ j A H∨(fun (cc J D:ℕ) (Nk L:ℝ) (W:ℕ) (ν:Fin W→ MeasureTheory.Measure Trajectory) (B:Fin W→ ℝ) (Mc:ℕ) (d₁ ρ Ξ ε:ℝ) (r:ℕ→ ℝ) (T:ℕ→ ℕ) (C:ℕ) (lev:Fin C→ ℕ) (γ:Fin C→ Fin W) (j:Fin C→ ℕ) (A:Fin C→ Set Trajectory) (H:Fin W→ Set Incidence)=>∃(b:Fin C) (ag:ℝ) (Mz MH:ℕ) (A0 Z a0 b0 h0 s0:ℝ) (S0:Poly) (f0:Base→ ℝ) (p0:Fin 7→ Base) (E0:Set Base) (c:Fin 3→ ℝ) (M:Matrix (Fin 3) (Fin 3) ℝ) (η:ℝ) (A':Set Trajectory) (S:Trajectory→ Set ℝ) (ct:Set Incidence),(fun (cc J D:ℕ) (A Z a b h s:ℝ) (S:Poly) (f:Base→ ℝ) (p:Fin 7→ Base) (E:Set Base)=>(2≤ A)∧(A^(J+1)≤ Z)∧(0< b)∧(b≤ a)∧(a≤ 1)∧(0< h)∧(h*(A^(J+1))^cc≤ b/a)∧(0≤ s)∧(b⁻¹≤ Z)∧(S.totalDegree≤ 2)∧(∀e,|S.coeff e|≤ Z)∧(∀u:Base,∀w:ℝ,|MvPolynomial.eval ![u 0,u 1,u 2,w] (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 S))|≤ A/a)∧(ContDiffOn ℝ 6 f (Metric.ball 0 3))∧(|f 0|≤ Z)∧(‖fderiv ℝ f 0‖≤ Z)∧(‖iteratedFDeriv ℝ 2 f 0‖≤ Z)∧(∀(c:ℝ) (L:Base→L[ℝ] ℝ),∃u∈Metric.closedBall (0:Base) 1,s≤|f u- c- L u|)∧(∀ε:ℝ,s< ε→ ∃(c:ℝ) (L:Base→L[ℝ] ℝ),∀u∈Metric.closedBall (0:Base) 1,|f u- c- L u|≤ ε)∧(∀i,p i 0=1∧‖p i‖≤ A)∧(∀i j k:Fin 7,i≠j→ i≠k→ j≠k→ A⁻¹≤|Matrix.det (Matrix.of fun r t:Fin 3=>(![p i,p j,p k] r) t)|)∧(MeasurableSet E)∧(E⊆ Metric.closedBall (0:Base) 1)∧(ENNReal.ofReal A⁻¹≤ MeasureTheory.volume E)∧(AlgebraicExtension D f)∧(∀i:Fin 7,AlgebraicExtension D (fun planarVelocity=> iteratedFDeriv ℝ 2 f planarVelocity (fun _=> p i)))∧(AlgebraicExtension D (fun planarVelocity=> MvPolynomial.eval ![planarVelocity 0,planarVelocity 1,planarVelocity 2,f planarVelocity] S/a))∧(∀i:Fin 7,AlgebraicExtension D (fun planarVelocity=> iteratedFDeriv ℝ 3 (fun z=> MvPolynomial.eval ![z 0,z 1,z 2,f z] S/a) planarVelocity (fun _=> p i)))∧(∀i:Fin 7,∀u∈E,|iteratedFDeriv ℝ 2 f u (fun _=> p i)|≤ A*(b+s*h))∧(∀u∈E,|MvPolynomial.eval ![u 0,u 1,u 2,f u] S/a|≤ A)∧(∀i:Fin 7,∀u∈E,|iteratedFDeriv ℝ 3 (fun z=> MvPolynomial.eval ![z 0,z 1,z 2,f z] S/a) u (fun _=> p i)|≤ A*b/a)) cc J D A0 Z a0 b0 h0 s0 S0 f0 p0 E0∧Ξ≤ ag∧ag≤ 1/8∧r (lev b)+2*ag*L≤ L∧0< B (γ b)∧0< η∧η≤ 1∧Mz*cc+2*MH+11≤ Mc∧Z≤ Nk^Mz∧(∀i,|c i|≤ Nk^MH)∧(∀i k,|M i k|≤ Nk^MH)∧|B (γ b)|≤ Nk^MH∧b0=(fun N r:ℝ=>(2:ℝ)^(-(⌊r*Real.log N/Real.log 2⌋:ℤ))) Nk (r (lev b)+ag*L)∧(fun η:ℝ=>(24/η)^2) η*(A0^(J+1))^cc≤ Nk^(ρ*Ξ*L+ε)∧MeasurableSet A'∧A'⊆ A b∧(∀l∈A',S l⊆ Set.Icc (0:ℝ) 1∧ENNReal.ofReal η≤ MeasureTheory.volume (S l))∧(∀l∈A',∀t∈S l,(fun x:Fin 4→ ℝ=>(WithLp.toLp 2 (fun i:Fin 3=> x i.castSucc),x 3)) (coordinateMap c M (B (γ b)) (point l ((j b:ℝ)/(2:ℝ)^T (lev b)+((2:ℝ)^T (lev b))⁻¹*t)))∈((fun (A b:ℝ) (S:Poly) (f:Base→ ℝ)=> {z| z.1∈Metric.closedBall 0 1∧|z.2- f z.1|≤ A*b∧A⁻¹≤|MvPolynomial.eval ![z.1 0,z.1 1,z.1 2,z.2] (MvPolynomial.pderiv 3 S)|∧|MvPolynomial.eval ![z.1 0,z.1 1,z.1 2,z.2] (MvPolynomial.pderiv 3 S)|≤ A}) A0 b0 S0 f0))∧(ct⊆ {p| p∈H (γ b)∧p.1∈A'∧p.2∈Set.Icc ((j b:ℝ)/(2:ℝ)^T (lev b)) (((j b:ℝ)+1)/(2:ℝ)^T (lev b))∧(fun x:Fin 4→ ℝ=>(WithLp.toLp 2 (fun i:Fin 3=> x i.castSucc),x 3)) (coordinateMap c M (B (γ b)) (point p.1 p.2))∈((fun (A b:ℝ) (S:Poly) (f:Base→ ℝ)=> {z| z.1∈Metric.closedBall 0 1∧|z.2- f z.1|≤ A*b∧A⁻¹≤|MvPolynomial.eval ![z.1 0,z.1 1,z.1 2,z.2] (MvPolynomial.pderiv 3 S)|∧|MvPolynomial.eval ![z.1 0,z.1 1,z.1 2,z.2] (MvPolynomial.pderiv 3 S)|≤ A}) A0 b0 S0 f0)})∧ENNReal.ofReal (Nk^(-((d₁*ag+ρ*Ξ)*L)- ε)/(2:ℝ)^T (lev b))*ν (γ b) (A b)≤ ((ν (γ b)).prod MeasureTheory.volume) ct) cc J D Nk L W ν B Mc d₁ ρ Ξ ε r T C lev γ j A H):ℕ→ ℕ→ ℕ→ ℝ→ ℝ→ (W:ℕ)→ (Fin W→ MeasureTheory.Measure Trajectory)→ (Fin W→ ℝ)→ ℕ→ ℝ→ ℝ→ ℝ→ ℝ→ (ℕ→ ℝ)→ (ℕ→ ℕ)→ (C:ℕ)→ (Fin C→ ℕ)→ (Fin C→ Fin W)→ (Fin C→ ℕ)→ (Fin C→ Set Trajectory)→ (Fin W→ Set Incidence)→ Prop))

def Grid := (((fun κ₁ ρ m s Ξ δ₀ u0=>(0< m∧ 0< s 0∧ (∀ i,i+1< m→ s i< s (i+1))∧ s (m-1)=1)∧ 0< Ξ∧ Ξ≤ 1/8∧ 0< δ₀∧ δ₀≤ ρ*Ξ∧ Even m∧ 2≤ m∧ (∀ i,s i= ((i:ℝ)+1)/(m:ℝ))∧ 1/(m:ℝ)≤ Ξ/κ₁∧ δ₀≤ Ξ/100∧ δ₀≤ u0/100∧ δ₀≤ ρ*Ξ/100∧ 0< u0∧ u0≤ 4*Ξ):ℝ→ ℝ→ ℕ→ (ℕ→ ℝ)→ ℝ→ ℝ→ ℝ→ Prop))

def JetBound := ((fun (D J:ℕ)=>∀ A:ℝ,2≤ A→ ∀ f:Base→ ℝ,AlgebraicExtension D f→ (∀ (E:Set Base) (planarVelocity:ℝ),MeasurableSet E→ E⊆ Metric.closedBall 0 1→ ENNReal.ofReal A⁻¹≤ MeasureTheory.volume E→ 0≤ planarVelocity→ (∀ x∈ E,|f x|≤ planarVelocity)→ ∀ j:ℕ,j≤ 6→ ∀ x∈ Metric.closedBall (0:Base) 2,‖iteratedFDeriv ℝ j f x‖≤ A^ J* planarVelocity)∧ (∀ (c:ℝ) (L:Base→L[ℝ] ℝ) (ε:ℝ),0< ε→ (∀ x∈ Metric.closedBall (0:Base) 1,|f x- c- L x|≤ ε)→ ∀ j:ℕ,2≤ j→ j≤ 6→ ∀ x∈ Metric.closedBall (0:Base) 2,‖iteratedFDeriv ℝ j f x‖≤ A^ J* ε)))

def PotentialAtlas := ((fun (Nk L:ℝ) (W:ℕ) (ω:Fin W→ ℝ) (ν:Fin W→ MeasureTheory.Measure Trajectory) (E:Fin W→ Set Incidence) (B:Fin W→ ℝ) (m:ℕ) (s r:ℕ→ ℝ) (T:ℕ→ ℕ) (nw:ℕ→ ℝ) (Ξ κ:ℝ) (Mf Df q:ℕ) (α e:ℝ) (C:ℕ) (lev:Fin C→ ℕ) (γ:Fin C→ Fin W) (j:Fin C→ ℕ) (R:Fin C→ Poly) (A:Fin C→ Set Trajectory) (F:Fin C→ Set Incidence) (H:Fin W→ Set Incidence)=>∃ (i:ℕ) (β:ℝ),i< m∧ 1/4≤ s i∧ s i≤ 1/2∧ 0< β∧ β≤ Ξ∧ ∃ (C₂:ℕ) (Χ:Fin C₂→ Fin C) (c₂ u₂:Fin C₂→ Plane) (Q₂:Fin C₂→ Matrix (Fin 2) (Fin 2) ℝ) (A₂:Fin C₂→ Set Trajectory) (F₂:Fin C₂→ Set Incidence) (P₂:Fin C₂→ MvPolynomial (Fin 3) ℝ) (lst₂:Fin W→ Observation→ Finset (Fin C₂)),(C₂:ℝ)≤ Nk^ Mf∧ (∀ b b',b≠ b'→ γ (Χ b)= γ (Χ b')→ j (Χ b)= j (Χ b')→ Disjoint (A₂ b) (A₂ b'))∧ (∀ w o,((lst₂ w o).card:ℝ)≤ Nk^ α)∧ (∀ b,lev (Χ b)= i∧ Chart Nk Mf Df (Nk^ α) (T i) (j (Χ b):ℝ) (r i) (B (γ (Χ b))) (E (γ (Χ b))) (c₂ b) (u₂ b) (Q₂ b) (R (Χ b)) (A₂ b) (F₂ b) (∀ p∈ F₂ b,b∈ lst₂ (γ (Χ b)) (observation (B (γ (Χ b))) (delta Nk L) p))∧ A₂ b⊆ A (Χ b)∧ F₂ b⊆ F (Χ b)∧ Nk^ (-(nw i+ β*L+ α))≤|Matrix.det (Q₂ b)| * (4:ℝ)^ T i∧|Matrix.det (Q₂ b)| * (4:ℝ)^ T i≤ Nk^ (-(nw i+ β*L))∧ (P₂ b).totalDegree≤ q∧ (∀ a,|(P₂ b).coeff a|≤ Nk^ Mf)∧ ∀ l∈ A₂ b,∀ t∈ Set.Icc ((j (Χ b):ℝ)/(2:ℝ)^T i) (((j (Χ b):ℝ)+1)/(2:ℝ)^T i),|(MvPolynomial.eval (point l t) (R (Χ b))- MvPolynomial.eval (fun a:Fin 3=>(point l t) a.castSucc) (P₂ b))- (MvPolynomial.eval (point l ((j (Χ b):ℝ)/(2:ℝ)^T i)) (R (Χ b))- MvPolynomial.eval (fun a:Fin 3=>(point l ((j (Χ b):ℝ)/(2:ℝ)^T i)) a.castSucc) (P₂ b))|≤ Nk^ α* delta Nk (r i+ e* (Real.log ((2:ℝ)^T i)/Real.log Nk)))∧ (∀ b:Fin C,i< lev b→ (2:ℝ)^T i* Nk^(β*L+|nw i| + 4*α)≤ (2:ℝ)^T (lev b)→ (({a:Fin C₂| γ (Χ a)= γ b∧ (F₂ a∩ F b).Nonempty}).ncard:ℝ)≤ Nk^α)∧ ENNReal.ofReal (Nk^(-α)*κ⁻¹/16)≤ ∑ b,ENNReal.ofReal (ω (γ (Χ b)))* ((ν (γ (Χ b))).prod MeasureTheory.volume) (F₂ b∩ H (γ (Χ b)))))

def CompletionAt := ((fun (cc J D q:ℕ) (d₁ κ₁ S η ρ e:ℝ) (m:ℕ) (s:ℕ→ ℝ) (Ξ δ₀ u0:ℝ)=>∀ N K L d W ω ν E P B f g G,Problem N K L d S η W ω ν E P B f g G→ (∀ r:ℝ,0≤ r→ r≤ L→|f r- f 0- d₁*r|≤ δ₀*L)→ ∀ Mp Dp Mf Df:ℕ,∃ M₀ D₀:ℕ,∀ Mi Di:ℕ,M₀≤ Mi→ D₀≤ Di→ ∀ τ:ℝ,0< τ→ ∃ α:ℝ,0< α∧ α≤ 1∧ ∃ σ:ℝ,0< σ∧ ∃ k₀:ℕ,∀ k,k₀≤ k→ ∀ r T nw κ C lev par γ j c u Q R A F lst,Path (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst→ ∀ H:Fin (W k)→ Set Incidence,(∀ w,MeasurableSet (H w)∧ H w⊆ {p| ∃ b:Fin C,lev b= m-1∧ γ b= w∧ p∈ F b})→ ENNReal.ofReal (κ⁻¹/2)≤ ∑ w,ENNReal.ofReal (ω k w)* ((ν k w).prod MeasureTheory.volume) (H w)→ PotentialAtlas (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw Ξ κ Mf Df q α e C lev γ j R A F H→ Width (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw Ξ Mi Di τ∨ Candidate cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ Ξ τ r T C lev γ j A H))

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
