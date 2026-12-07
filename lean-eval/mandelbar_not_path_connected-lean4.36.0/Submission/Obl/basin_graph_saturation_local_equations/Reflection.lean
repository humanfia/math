import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Shrinking
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open scoped ComplexConjugate

/-- The basin conjugacy extends to the connected inverse component by the
identity theorem. -/
lemma conjugacy_on_inverse_component {F G E : ℂ → ℂ} {U V A : Set ℂ} {a : ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hE : AnalyticOnNhd ℂ E A) (hU : IsOpen U) (hUc : IsPreconnected U)
    (ha : a ∈ U) (hmap : MapsTo F U U) (hUV : U ⊆ V) (hVA : V ⊆ A)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (he : ∀ w ∈ U, E (F w) = G (E w)) :
    ∀ w ∈ connectedComponentIn (F ⁻¹' V) a, E (F w) = G (E w) := by
  have hUD : U ⊆ connectedComponentIn (F ⁻¹' V) a :=
    hUc.subset_connectedComponentIn ha (fun w hw => hUV (hmap hw))
  have hleft : AnalyticOnNhd ℂ (fun w => E (F w))
      (connectedComponentIn (F ⁻¹' V) a) := by
    intro w hw
    exact (hE _ (hVA (connectedComponentIn_subset (F ⁻¹' V) a hw))).comp
      (hF w (mem_univ w))
  have hright : AnalyticOnNhd ℂ (fun w => G (E w))
      (connectedComponentIn (F ⁻¹' V) a) := by
    intro w hw
    exact (hG _ (mem_univ _)).comp (hE _ (hVA (hcompact (subset_closure hw))))
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright
    isPreconnected_connectedComponentIn (hUD ha)
    (Filter.Eventually.mono (hU.mem_nhds ha) fun w hw => he w hw)

/-- A derivative which is nonzero somewhere makes an entire map open. -/
lemma isOpenMap_of_analytic_nonzero_deriv {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hd : deriv F z ≠ 0) : IsOpenMap F := by
  rcases hF.is_constant_or_isOpenMap with ⟨b, hb⟩ | ho
  · have hf : F = fun _ => b := funext hb
    simp only [hf, deriv_const, ne_eq, not_true_eq_false] at hd
  · exact ho

/-- Combine the analytic continuation on the inverse component with compact
shrinking of its backward orbits. -/
theorem saturation_eq_of_basin_neighborhood {F G E : ℂ → ℂ} {U V A W : Set ℂ} {a z : ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hd : deriv F z ≠ 0) (hE : AnalyticOnNhd ℂ E A)
    (hU : IsOpen U) (hUc : IsPreconnected U) (ha : a ∈ U) (hmap : MapsTo F U U)
    (hV : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (hUV : closure U ⊆ V) (hVA : V ⊆ A)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (hfilled : ∀ w : ℂ, (∀ n : ℕ, F^[n] w ∈ connectedComponentIn (F ⁻¹' V) a) → w ∈ closure U)
    (he : ∀ w ∈ U, E (F w) = G (E w))
    (hW : IsOpen W) (hUW : closure U ⊆ W) (hWV : W ⊆ V) :
    saturation F G E W = saturation F G E V := by
  have hFc : Continuous F := continuousOn_univ.mp hF.continuousOn
  have hGc : Continuous G := continuousOn_univ.mp hG.continuousOn
  exact saturation_eq_of_shrink hFc hGc (isOpenMap_of_analytic_nonzero_deriv hF hd)
    hV hVc hVb (hUV (subset_closure (hmap ha))) hcompact hfilled
    (conjugacy_on_inverse_component hF hG hE hU hUc ha hmap
      (subset_closure.trans hUV) hVA hcompact he) hW hUW hWV

/-- Conjugation followed by interchange of the coordinates. -/
def conjugateSwap (p : ℂ × ℂ) : ℂ × ℂ := (conj p.2, conj p.1)

lemma continuous_conjugateSwap : Continuous conjugateSwap := by
  exact (Complex.continuous_conj.comp continuous_snd).prodMk
    (Complex.continuous_conj.comp continuous_fst)

lemma conjugateSwap_involutive : Involutive conjugateSwap := by
  intro p
  simp only [conjugateSwap, Complex.conj_conj]

/-- A graph invariant under its antiholomorphic reflection has a saturation
invariant under conjugate interchange, when the two maps are conjugate. -/
theorem conjugateSwap_mapsTo_saturation {F G E : ℂ → ℂ} {W : Set ℂ}
    (hconj : ∀ w : ℂ, G (conj w) = conj (F w))
    (hW : MapsTo (fun w => conj (E w)) W W)
    (hE : ∀ w ∈ W, conj (E (conj (E w))) = w) :
    MapsTo conjugateSwap (saturation F G E W) (saturation F G E W) := by
  have hcomm : Function.Commute conjugateSwap (Prod.map F G) := by
    intro p
    apply Prod.ext
    · change conj (G p.2) = F (conj p.2)
      simpa only [Complex.conj_conj] using congrArg conj (hconj (conj p.2))
    · exact (hconj p.1).symm
  apply MapsTo.closure _ continuous_conjugateSwap
  intro p hp
  obtain ⟨n, q, ⟨w, hw, rfl⟩, rfl⟩ := mem_iUnion.mp hp
  refine mem_iUnion.mpr ⟨n, (conj (E w), E (conj (E w))),
    ⟨conj (E w), hW hw, rfl⟩, ?_⟩
  have he : E (conj (E w)) = conj w := by
    simpa only [Complex.conj_conj] using congrArg conj (hE w hw)
  rw [he]
  exact (hcomm.iterate_right n (w, E w)).symm

/-- The reflection on the basin allows a symmetric smaller neighbourhood of
its closure inside any given neighbourhood. -/
lemma exists_symmetric_neighborhood {E : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hE : ContinuousOn E V) (hUV : closure U ⊆ V)
    (himage : E '' U = conj '' U)
    (hinv : ∀ w ∈ V, conj (E (conj (E w))) = w) :
    ∃ W : Set ℂ, IsOpen W ∧ closure U ⊆ W ∧ W ⊆ V ∧
      MapsTo (fun w => conj (E w)) W W := by
  let R : ℂ → ℂ := fun w => conj (E w)
  have hRc : ContinuousOn R V := Complex.continuous_conj.comp_continuousOn hE
  have hRU : MapsTo R U U := by
    intro w hw
    have hm : E w ∈ conj '' U := himage ▸ mem_image_of_mem E hw
    obtain ⟨v, hv, he⟩ := hm
    simpa only [R, ← he, Complex.conj_conj] using hv
  have hRcl : MapsTo R (closure U) (closure U) :=
    hRU.closure_of_continuousOn (hRc.mono hUV)
  refine ⟨V ∩ R ⁻¹' V, hRc.isOpen_inter_preimage hV hV,
    fun w hw => ⟨hUV hw, hUV (hRcl hw)⟩, inter_subset_left, ?_⟩
  intro w hw
  exact ⟨hw.2, by change R (R w) ∈ V; simpa only [R, hinv w hw.1] using hw.1⟩

/-- The original basin graph saturation inherits the reflection even when the
chosen starting neighbourhood was not itself symmetric. -/
theorem conjugateSwap_mapsTo_basin_saturation {F G E : ℂ → ℂ} {U V A : Set ℂ} {a z : ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hd : deriv F z ≠ 0) (hE : AnalyticOnNhd ℂ E A)
    (hU : IsOpen U) (hUc : IsPreconnected U) (ha : a ∈ U) (hmap : MapsTo F U U)
    (hV : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (hUV : closure U ⊆ V) (hVA : V ⊆ A)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (hfilled : ∀ w : ℂ, (∀ n : ℕ, F^[n] w ∈ connectedComponentIn (F ⁻¹' V) a) → w ∈ closure U)
    (he : ∀ w ∈ U, E (F w) = G (E w))
    (hconj : ∀ w : ℂ, G (conj w) = conj (F w))
    (himage : E '' U = conj '' U)
    (hinv : ∀ w ∈ A, conj (E (conj (E w))) = w) :
    MapsTo conjugateSwap (saturation F G E V) (saturation F G E V) := by
  obtain ⟨W, hW, hUW, hWV, hRW⟩ := exists_symmetric_neighborhood hV
    (hE.continuousOn.mono hVA) hUV himage (fun w hw => hinv w (hVA hw))
  rw [← saturation_eq_of_basin_neighborhood hF hG hd hE hU hUc ha hmap
    hV hVc hVb hUV hVA hcompact hfilled he hW hUW hWV]
  exact conjugateSwap_mapsTo_saturation hconj hRW (fun w hw => hinv w (hVA (hWV hw)))

/-- Reflection turns the supplied vertical bound into the analogous horizontal
bound. In particular both coordinate projections are proper once the set is closed. -/
theorem horizontal_bound_of_conjugateSwap {C : Set (ℂ × ℂ)}
    (hC : MapsTo conjugateSwap C C)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖y‖ ≤ r → ‖x‖ ≤ s := by
  intro r
  obtain ⟨s, hs⟩ := hbound r
  refine ⟨s, fun x y hxy hy => ?_⟩
  simpa only [Complex.norm_conj] using hs (conj y) (conj x) (hC hxy)
    (by simpa only [Complex.norm_conj] using hy)

end Submission.Obl.basin_graph_saturation_local_equations
