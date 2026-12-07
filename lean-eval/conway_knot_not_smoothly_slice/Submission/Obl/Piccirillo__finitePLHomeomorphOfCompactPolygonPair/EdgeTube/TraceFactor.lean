-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceFactor.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceCommutation

open Set Function LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- A transverse injection reached by an isotopy through injections fixing
the marked center. The intermediate charts may have proper open image. -/
structure TransverseIsotopy (m : V) (d : V → V) where
  run : ℝ → V → V
  cont : Continuous (uncurry run)
  inj : ∀ t ∈ Icc (0:ℝ) 1, Injective (run t)
  start : ∀ x, run 0 x = x
  fin : ∀ x, run 1 x = d x
  mark : ∀ t ∈ Icc (0:ℝ) 1, run t m = m

/-- Realize the transverse injection on the central part of the upper
trace while fixing the entire lower half-space. -/
private theorem adjust_upper (e : (V × ℝ) ≃ₜ R3) {m : V} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (f g : BlockChart m a b)
    (D : TransverseIsotopy m f.transverse) :
    ∃ w : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ∉ Ioo (1/2:ℝ) 1 → w x = x) ∧
      ∀ t ∈ Icc (0:ℝ) (1/2), w (shift (1/2) (g.map (m,t))) =
        shift (1/2) (f.transverse (g.map (m,t)).1,(g.map (m,t)).2) := by
  let l := (1+a)/2
  let r := (1+(b+1/2))/2
  have la : l < a+1/2 := by dsimp [l]; linarith
  have lh : 1/2 < l := by dsimp [l]; linarith
  have rb : b+1/2 < r := by dsimp [r]; linarith
  have rh : r < 1 := by dsimp [r]; linarith
  obtain ⟨χ,c₀,c₁,rangeχ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_Ioo.isClosed_compl : IsClosed (Ioo l r)ᶜ) (isClosed_Icc : IsClosed (Icc (a+1/2) (b+1/2)))
    (disjoint_left.mpr (fun _ out h => out ⟨la.trans_le h.1,h.2.trans_lt rb⟩))
  let H (s : ℝ) (z : V × ℝ) := (D.run (s * χ z.2) z.1,z.2)
  have cont : Continuous (uncurry H) := by
    change Continuous (fun p : ℝ × (V × ℝ) => (D.run (p.1 * χ p.2.2) p.2.1,p.2.2))
    have ci : Continuous (fun p : ℝ × (V × ℝ) => (p.1 * χ p.2.2,p.2.1)) := by fun_prop
    exact (D.cont.comp ci).prodMk (continuous_snd.comp continuous_snd)
  have prodI (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s * χ t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 (rangeχ t).1,(mul_le_mul_of_nonneg_right hs.2 (rangeχ t).1).trans (by simpa using (rangeχ t).2)⟩
  have inj (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Injective (H s) := by
    rintro ⟨x,t⟩ ⟨y,q⟩ eq
    have eqH := congrArg Prod.snd eq
    change t = q at eqH
    subst q
    exact Prod.ext (D.inj _ (prodI _ _ hs) (congrArg Prod.fst eq)) rfl
  let C := (shift (1/2) ∘ g.map) '' (({m} : Set V) ×ˢ Icc (0:ℝ) (1/2))
  let S : Set (V × ℝ) := Prod.snd ⁻¹' (Icc l r)ᶜ
  let U : Set (V × ℝ) := Prod.snd ⁻¹' Ioo (1/2:ℝ) 1
  obtain ⟨w,off,eq⟩ := transport_in_coordinates e H
    ((isCompact_singleton.prod isCompact_Icc).image ((shift _).continuous.comp g.cont) : IsCompact C)
    (isClosed_Icc.isOpen_compl.preimage continuous_snd : IsOpen S) (isOpen_Ioo.preimage continuous_snd : IsOpen U)
    cont inj (fun s _ z hz => by
      have ch : χ z.2 = 0 := c₀ (fun h => hz (Ioo_subset_Icc_self h))
      change (D.run (s * χ z.2) z.1,z.2) = (D.run (0 * χ z.2) z.1,z.2)
      rw [ch,mul_zero,zero_mul]) (fun _ _ z hz => by
      have h : z.2 ∈ Icc l r := not_not.mp hz.2
      exact ⟨lh.trans_le h.1,h.2.trans_lt rh⟩)
  refine ⟨w,off,fun t ht => ?_⟩
  let z := shift (1/2) (g.map (m,t))
  have act := eq z ⟨(m,t),⟨rfl,ht⟩,rfl⟩
  change w (D.run (0 * χ z.2) z.1,z.2) = (D.run (1 * χ z.2) z.1,z.2) at act
  simp only [zero_mul,one_mul,D.start,Prod.mk.eta] at act
  change w z = _
  rw [act]
  by_cases ht' : t ∈ Ioo a b
  · obtain ⟨lo,hi⟩ := g.inside (m,t) ht'
    have ch : χ z.2 = 1 := c₁ ⟨by change a+1/2 ≤ 1/2+_; linarith,by change 1/2+_ ≤ b+1/2; linarith⟩
    rw [ch,D.fin]
    rfl
  · have val : g.map (m,t) = (m,t) := (g.off _ ht').trans (by rw [g.mark])
    have zm : z.1 = m := by simp [z,val,shift_apply]
    rw [zm,D.mark _ (rangeχ _),val,f.mark]
    exact Prod.ext rfl (by simp [z,val,shift_apply])

/-- If a two-piece unknotted trace admits separate thickened charts for its
two halves, the first half extends by itself, pointwise relative to both
exterior rays. One ambient presentation of the pair suffices. -/
theorem extract_first_of_thickenings (e : (V × ℝ) ≃ₜ R3) {m : V} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (f g : BlockChart m a b)
    (D : TransverseIsotopy m f.transverse)
    (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (left : ∀ t ∈ Icc (0:ℝ) (1/2), u (m,t) = f.map (m,t))
    (right : ∀ t ∈ Icc (0:ℝ) (1/2), u (m,1/2+t) = shift (1/2) (g.map (m,t))) :
    ∃ W : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ≤ 0 → W x = x) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2), W (m,t) = u (m,t)) ∧
      ∀ t : ℝ, 1/2 ≤ t → W (m,t) = (m,t) := by
  obtain ⟨w,sw,act⟩ := adjust_upper e ha hb f g D
  let A := u.trans w
  have sa (z : V × ℝ) (hz : z.2 ∉ Ioo (0:ℝ) 1) : A z = z := by
    change w (u z) = z
    rw [off _ hz,sw _ (fun h => hz ⟨(by linarith [h.1]),h.2⟩)]
  have bound (F : BlockChart m a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      (F.map (m,t)).2 ∈ Icc (0:ℝ) (1/2) := by
    rw [← F.atHeight_zero]
    exact F.height_bounds (by linarith) (by linarith) ht
  have join (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : A (m,t) = f.atHeight 0 (g.atHeight (1/2) (m,t)) := by
    change w (u (m,t)) = _
    by_cases h : t ≤ 1/2
    · rw [left t ⟨ht.1,h⟩,sw _ (fun hh => (bound f t ⟨ht.1,h⟩).2.not_gt hh.1),
        g.atHeight_off _ _ (fun hh => by change a+1/2 < t ∧ _ at hh; linarith [hh.1]),g.mark,f.atHeight_zero]
    · let q := t-1/2
      have hq : q ∈ Icc (0:ℝ) (1/2) := ⟨by dsimp [q]; linarith,by dsimp [q]; linarith [ht.2]⟩
      have split : t = 1/2+q := by dsimp [q]; ring
      rw [split,right q hq,act q hq,show (m,1/2+q) = shift (1/2) (m,q) from rfl,g.atHeight_shift,
        f.atHeight_off _ _ (fun hh => by change _ ∧ 1/2+_ < b+0 at hh; linarith [hh.2,(bound g q hq).1])]
      rfl
  obtain ⟨W,wo,wl,wr⟩ := extract_first_block e ha hb f g A sa join
  exact ⟨W,wo,fun t ht => (wl t ht).trans (left t ht).symm,wr⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
