import Submission.Obl.Piccirillo__shearedBandToGrid.Winding

/-! Compatibility on the boundaries of the closed triangles follows by
perturbation. If two affine prescriptions disagree at a common point, their
barycentric weights detect some displacement of the vertices. Moving both
weight vectors slightly toward their respective centroids, we can correct
their difference by an arbitrarily small rank-one displacement of the mesh.
The resulting two triangle interiors overlap, contradicting winding number one. -/

namespace Submission.Obl.Piccirillo__shearedBandToGrid

open Set Filter Submission.Lib.KirbyBands
open scoped Topology

structure SquareCorners (p : ℕ → Plane) (W : Window) (a b c d : ℕ) : Prop where
  bl : p a = (W.l,W.b)
  br : p b = (W.r,W.b)
  tr : p c = (W.r,W.t)
  tl : p d = (W.l,W.t)

private theorem continuous_central {E : Type*} [AddCommGroup E] [Module ℚ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℚ E]
    (u : Weights) (f : Face) (p : ℕ → E) : Continuous (fun t => (u.central t).onFace f p) := by
  unfold Weights.central Weights.onFace Weights.blend
  fun_prop

theorem squareCoherent {fs p q a b c d W} (bal : BalancedBoundary fs (squareRim a b c d))
    (pos : Positive fs p) (sp : SquareCorners p W a b c d) (sq : SquareCorners q W a b c d)
    (wide : W.l < W.r) : Coherent fs p q := by
  intro f hf g hg x hx
  by_contra different
  have ne : f ≠ g := fun e => different (e ▸ rfl)
  obtain ⟨u,ua,ub,uc,ut,ux⟩ := Weights.exists_onFace hx.1
  obtain ⟨v,va,vb,vc,vt,vx⟩ := Weights.exists_onFace hx.2
  have disagree : u.onFace f q ≠ v.onFace g q := by
    rwa [← u.chart pos.regular q hf ut,← v.chart pos.regular q hg vt,ux,vx]
  obtain ⟨L,hL⟩ : ∃ L : Plane →ₗ[ℚ] ℚ, L (u.onFace f q) ≠ L (v.onFace g q) := by
    by_cases h : (u.onFace f q).1 = (v.onFace g q).1
    · exact ⟨LinearMap.snd ℚ ℚ ℚ,fun e => disagree (Prod.ext h e)⟩
    · exact ⟨LinearMap.fst ℚ ℚ ℚ,h⟩
  let k (i : ℕ) := L (q i - p i)
  have evalK (w : Weights) (f : Face) : w.onFace f k = L (w.onFace f q) - L (w.onFace f p) := by
    simp [Weights.onFace,Weights.blend,k,map_add,map_sub]
    ring
  let D (t : ℚ) := (u.central t).onFace f k - (v.central t).onFace g k
  let X (t : ℚ) := (v.central t).onFace g p - (u.central t).onFace f p
  let V (t : ℚ) := (D t)⁻¹ • X t
  let sites (t : ℚ) (i : ℕ) := p i + k i • V t
  have d0 : D 0 ≠ 0 := by
    simpa only [D,Weights.central_zero,evalK,ux,vx,sub_sub_sub_cancel_right,sub_ne_zero] using hL
  have x0 : X 0 = 0 := by simp [X,Weights.central_zero,ux,vx]
  have base (i) : sites 0 i = p i := by simp [sites,V,x0]
  have ed : Continuous D := (continuous_central u f k).sub (continuous_central v g k)
  have ex : Continuous X := (continuous_central v g p).sub (continuous_central u f p)
  have ev : ContinuousAt V 0 := (ed.continuousAt.inv₀ d0).smul ex.continuousAt
  have continuousSite (i : ℕ) : ContinuousAt (fun t => sites t i) 0 := by
    change ContinuousAt (fun t : ℚ => p i + k i • V t) 0
    exact continuousAt_const.add (ev.const_smul (k i))
  have positive : ∀ᶠ t in 𝓝 (0:ℚ), Positive fs (sites t) := by
    apply fs.finite_toSet.eventually_all.mpr
    intro h hh
    have C : ContinuousAt (fun t => area (sites t h.a) (sites t h.b) (sites t h.c)) 0 := by
      unfold area
      fun_prop (disch := solve | apply continuousSite)
    exact continuousAt_const.eventually_lt C (by simpa only [base] using pos h hh)
  have good : ∀ᶠ t in 𝓝 (0:ℚ), D t ≠ 0 ∧ t < 1 ∧ Positive fs (sites t) :=
    (ed.continuousAt.eventually_ne d0).and ((gt_mem_nhds (by norm_num : (0:ℚ)<1)).and positive)
  obtain ⟨l,r,⟨hl,hr⟩,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  let t := r/2
  have tp : 0 < t := half_pos hr
  obtain ⟨den,lt,newPos⟩ := small ⟨hl.trans tp,half_lt_self hr⟩
  have moved (w : Weights) (s : Face) :
      w.onFace s (sites t) = w.onFace s p + w.onFace s k • V t := by
    simp only [Weights.onFace,Weights.blend,sites,smul_add,smul_smul,add_smul,smul_eq_mul]
    abel
  have meet : (u.central t).onFace f (sites t) = (v.central t).onFace g (sites t) := by
    rw [moved,moved]
    have h : D t • V t = X t := by
      change D t • ((D t)⁻¹ • X t) = X t
      rw [smul_smul,mul_inv_cancel₀ den,one_smul]
    dsimp only [D,X] at h
    rw [sub_smul] at h
    linear_combination (norm := module) h
  have fix {i} (e : q i = p i) : sites t i = p i := by simp [sites,k,e]
  have cap := square_capacity ((fix (sq.bl.trans sp.bl.symm)).trans sp.bl)
    ((fix (sq.br.trans sp.br.symm)).trans sp.br) ((fix (sq.tr.trans sp.tr.symm)).trans sp.tr)
    ((fix (sq.tl.trans sp.tl.symm)).trans sp.tl) wide
  obtain ⟨u₁,u₂,u₃⟩ := Weights.central_pos ua ub uc tp lt
  obtain ⟨v₁,v₂,v₃⟩ := Weights.central_pos va vb vc tp lt
  have one := winding_core (newPos f hf) (Weights.central_total ut t) u₁ u₂ u₃
  have two := winding_core (newPos g hg) (Weights.central_total vt t) v₁ v₂ v₃
  rw [← meet] at two
  exact interiors_disjoint bal newPos cap hf hg ne one two

end Submission.Obl.Piccirillo__shearedBandToGrid
