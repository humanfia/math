import Submission.P2M.Context_b3bd3dba692a4b9ca8e15ba12c85b374
import Submission.Definitions.Def_Geometry_Equichordal_UpperCrosscut
import Submission.Theorems.Thm_Geometry_Equichordal_rectangle_paths_intersect
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
                                                         
                                                                  
                                            
                                      
                     

namespace Geometry.Equichordal

open Topology Filter Metric Set

private theorem UpperCrosscut.path_im_nonneg (γ : UpperCrosscut)
    (t : Set.Icc (0 : ℝ) 1) : 0 ≤ (γ.path t).im := by
  by_cases h0 : t.1 = 0
  · have ht : t = ⟨0, by norm_num⟩ := Subtype.ext h0
    rw [ht, γ.endpoint_zero]
    simp
  by_cases h1 : t.1 = 1
  · have ht : t = ⟨1, by norm_num⟩ := Subtype.ext h1
    rw [ht, γ.endpoint_one]
    simp
  exact (γ.interior_upper ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0),
    lt_of_le_of_ne t.2.2 h1⟩).le

private theorem UpperCrosscut.parameter_endpoint_of_im_nonpos
    (γ : UpperCrosscut)
    (t : Set.Icc (0 : ℝ) 1) (ht : (γ.path t).im ≤ 0) :
    t.1 = 0 ∨ t.1 = 1 := by
  by_cases h0 : t.1 = 0
  · exact Or.inl h0
  by_cases h1 : t.1 = 1
  · exact Or.inr h1
  exfalso
  have hpos := γ.interior_upper ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0),
    lt_of_le_of_ne t.2.2 h1⟩
  linarith

private theorem UpperCrosscut.re_eq_endpoint_of_im_nonpos
    (γ : UpperCrosscut) (t : Set.Icc (0 : ℝ) 1)
    (ht : (γ.path t).im ≤ 0) :
    (γ.path t).re = γ.left ∨ (γ.path t).re = γ.right := by
  rcases γ.parameter_endpoint_of_im_nonpos t ht with h0 | h1
  · left
    have ht' : t = ⟨0, by norm_num⟩ := Subtype.ext h0
    have hp : γ.path t = (γ.left : ℂ) := by
      rw [ht']
      exact γ.endpoint_zero
    simpa using congrArg Complex.re hp
  · right
    have ht' : t = ⟨1, by norm_num⟩ := Subtype.ext h1
    have hp : γ.path t = (γ.right : ℂ) := by
      rw [ht']
      exact γ.endpoint_one
    simpa using congrArg Complex.re hp

private theorem segment_coordinates {x y z : ℂ}
    (hz : z ∈ Set.range (Path.segment x y)) :
    ∃ r q : ℝ, 0 ≤ r ∧ 0 ≤ q ∧ r + q = 1 ∧
      r * x.re + q * y.re = z.re ∧ r * x.im + q * y.im = z.im := by
  rw [Path.range_segment] at hz
  rcases hz with ⟨r, q, hr, hq, hrq, hz⟩
  refine ⟨r, q, hr, hq, hrq, ?_, ?_⟩
  · simpa using congrArg Complex.re hz
  · simpa using congrArg Complex.im hz

private theorem upperCrosscuts_intersect_ordered
    (α β : UpperCrosscut)
    (halt : α.left < β.left ∧ β.left < α.right ∧ α.right < β.right) :
    ∃ s t : Set.Ioo (0 : ℝ) 1,
      α.path ⟨s, s.2.1.le, s.2.2.le⟩ =
        β.path ⟨t, t.2.1.le, t.2.2.le⟩ := by
  have hcompact : IsCompact (Set.range α.path ∪ Set.range β.path) :=
    (isCompact_range α.path.continuous).union (isCompact_range β.path.continuous)
  obtain ⟨M, hMpos, hM⟩ := hcompact.isBounded.exists_pos_norm_lt
  let L : ℝ := -M - 2
  let R : ℝ := M + 2
  let B : ℝ := -M - 2
  let H : ℝ := M + 2
  let low : ℝ := -M - 1
  let rect : Set ℂ := {z | L ≤ z.re ∧ z.re ≤ R ∧ B ≤ z.im ∧ z.im ≤ H}
  have hLR : L < R := by dsimp [L, R]; linarith
  have hBH : B < H := by dsimp [B, H]; linarith
  have hrectconv : Convex ℝ rect := by
    simpa only [rect, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
      (((convex_halfSpace_re_ge L).inter (convex_halfSpace_re_le R)).inter
        (convex_halfSpace_im_ge B)).inter (convex_halfSpace_im_le H)
  have hαrect (t : Set.Icc (0 : ℝ) 1) : α.path t ∈ rect := by
    have hzM : ‖α.path t‖ < M := hM _ (Or.inl ⟨t, rfl⟩)
    have hre : |(α.path t).re| < M :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hzM
    have him : |(α.path t).im| < M :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hzM
    rcases abs_lt.mp hre with ⟨hrelo, hrehi⟩
    rcases abs_lt.mp him with ⟨himlo, himhi⟩
    dsimp [rect, L, R, B, H]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hβrect (t : Set.Icc (0 : ℝ) 1) : β.path t ∈ rect := by
    have hzM : ‖β.path t‖ < M := hM _ (Or.inr ⟨t, rfl⟩)
    have hre : |(β.path t).re| < M :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hzM
    have him : |(β.path t).im| < M :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hzM
    rcases abs_lt.mp hre with ⟨hrelo, hrehi⟩
    rcases abs_lt.mp him with ⟨himlo, himhi⟩
    dsimp [rect, L, R, B, H]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let a : ℂ := α.left
  let b : ℂ := α.right
  let c : ℂ := β.left
  let d : ℂ := β.right
  let pL : ℂ := ⟨L, low⟩
  let aLow : ℂ := ⟨α.left, low⟩
  let bLow : ℂ := ⟨α.right, low⟩
  let pR : ℂ := ⟨R, low⟩
  let pB : ℂ := ⟨β.left, B⟩
  let r0 : ℂ := R
  let pH : ℂ := ⟨R, H⟩
  have haRect : a ∈ rect := by
    change (α.left : ℂ) ∈ rect
    rw [← α.endpoint_zero]
    exact hαrect ⟨0, by norm_num⟩
  have hbRect : b ∈ rect := by
    change (α.right : ℂ) ∈ rect
    rw [← α.endpoint_one]
    exact hαrect ⟨1, by norm_num⟩
  have hcRect : c ∈ rect := by
    change (β.left : ℂ) ∈ rect
    rw [← β.endpoint_zero]
    exact hβrect ⟨0, by norm_num⟩
  have hdRect : d ∈ rect := by
    change (β.right : ℂ) ∈ rect
    rw [← β.endpoint_one]
    exact hβrect ⟨1, by norm_num⟩
  have hpLRect : pL ∈ rect := by
    dsimp [pL, rect, L, R, B, H, low]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have haLowRect : aLow ∈ rect := by
    rcases haRect with ⟨haL, haR, _, _⟩
    dsimp [aLow, rect, B, H, low]
    exact ⟨haL, haR, by linarith, by linarith⟩
  have hbLowRect : bLow ∈ rect := by
    rcases hbRect with ⟨hbL, hbR, _, _⟩
    dsimp [bLow, rect, B, H, low]
    exact ⟨hbL, hbR, by linarith, by linarith⟩
  have hpRRect : pR ∈ rect := by
    dsimp [pR, rect, L, R, B, H, low]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hpBRect : pB ∈ rect := by
    rcases hcRect with ⟨hcL, hcR, _, _⟩
    dsimp [pB, rect]
    exact ⟨hcL, hcR, le_rfl, hBH.le⟩
  have hr0Rect : r0 ∈ rect := by
    dsimp [r0, rect]
    exact ⟨hLR.le, le_rfl, by dsimp [B]; linarith, by dsimp [H]; linarith⟩
  have hpHRect : pH ∈ rect := by
    dsimp [pH, rect]
    exact ⟨hLR.le, le_rfl, hBH.le, le_rfl⟩
  let αp : Path a b := ⟨α.path, α.endpoint_zero, α.endpoint_one⟩
  let βp : Path c d := ⟨β.path, β.endpoint_zero, β.endpoint_one⟩
  let fPath : Path pL pR :=
    ((((Path.segment pL aLow).trans (Path.segment aLow a)).trans αp).trans
      (Path.segment b bLow)).trans (Path.segment bLow pR)
  let gPath : Path pB pH :=
    (((Path.segment pB c).trans βp).trans (Path.segment d r0)).trans
      (Path.segment r0 pH)
  have hsegment {x y : ℂ} (hx : x ∈ rect) (hy : y ∈ rect) :
      Set.range (Path.segment x y) ⊆ rect := by
    rw [Path.range_segment]
    exact hrectconv.segment_subset hx hy
  have hfRect : Set.range fPath ⊆ rect := by
    simp only [fPath, Path.trans_range]
    exact union_subset (union_subset (union_subset (union_subset
      (hsegment hpLRect haLowRect) (hsegment haLowRect haRect))
      (fun _ ⟨t, ht⟩ => ht ▸ hαrect t)) (hsegment hbRect hbLowRect))
      (hsegment hbLowRect hpRRect)
  have hgRect : Set.range gPath ⊆ rect := by
    simp only [gPath, Path.trans_range]
    exact union_subset (union_subset (union_subset
      (hsegment hpBRect hcRect) (fun _ ⟨t, ht⟩ => ht ▸ hβrect t))
      (hsegment hdRect hr0Rect)) (hsegment hr0Rect hpHRect)
  obtain ⟨s, t, hPath⟩ := rectangle_paths_intersect hLR hBH
    fPath.continuous gPath.continuous
    (fun s => hfRect (Set.mem_range_self s))
    (fun t => hgRect (Set.mem_range_self t))
    (by simp [fPath, pL]) (by simp [fPath, pR])
    (by simp [gPath, pB]) (by simp [gPath, pH])
  have hlow : low < 0 := by dsimp [low]; linarith
  have haL : L ≤ α.left := by simpa [a] using haRect.1
  have hbR : α.right ≤ R := by simpa [b] using hbRect.2.1
  have hcB : B ≤ 0 := by
    have := hcRect.2.2.1
    simpa [c] using this
  have hdR : β.right ≤ R := by simpa [d] using hdRect.2.1
  have hFL {z : ℂ} (hz : z ∈ Set.range (Path.segment pL aLow)) :
      z.im = low ∧ z.re ≤ α.left := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [pL, aLow] at hre him
    constructor
    · nlinarith
    · nlinarith
  have hFA {z : ℂ} (hz : z ∈ Set.range (Path.segment aLow a)) :
      z.re = α.left ∧ z.im ≤ 0 := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [aLow, a] at hre him
    constructor <;> nlinarith
  have hFB {z : ℂ} (hz : z ∈ Set.range (Path.segment b bLow)) :
      z.re = α.right ∧ z.im ≤ 0 := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [b, bLow] at hre him
    constructor <;> nlinarith
  have hFR {z : ℂ} (hz : z ∈ Set.range (Path.segment bLow pR)) :
      z.im = low ∧ α.right ≤ z.re := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [bLow, pR] at hre him
    constructor
    · nlinarith
    · nlinarith
  have hGB {z : ℂ} (hz : z ∈ Set.range (Path.segment pB c)) :
      z.re = β.left ∧ z.im ≤ 0 := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [pB, c] at hre him
    constructor <;> nlinarith
  have hGD {z : ℂ} (hz : z ∈ Set.range (Path.segment d r0)) :
      z.im = 0 ∧ β.right ≤ z.re := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [d, r0] at hre him
    constructor
    · nlinarith
    · nlinarith
  have hGH {z : ℂ} (hz : z ∈ Set.range (Path.segment r0 pH)) :
      z.re = R ∧ 0 ≤ z.im := by
    rcases segment_coordinates hz with ⟨r, q, hr, hq, hrq, hre, him⟩
    dsimp [r0, pH] at hre him
    constructor
    · nlinarith
    · nlinarith
  -- The auxiliary segments were chosen in disjoint regions, so the forced
  -- intersection belongs to the two original crosscuts.
  have horig : ∃ u v : Set.Icc (0 : ℝ) 1, α.path u = β.path v := by
    let z : ℂ := fPath s
    have hzf : z ∈ Set.range fPath := by
      exact ⟨s, rfl⟩
    have hzg : z ∈ Set.range gPath := by
      refine ⟨t, ?_⟩
      exact hPath.symm
    simp only [fPath, Path.trans_range] at hzf
    simp only [gPath, Path.trans_range] at hzg
    have hfclass :
        ((z.im = low ∧ (z.re ≤ α.left ∨ α.right ≤ z.re)) ∨
          (z.im ≤ 0 ∧ (z.re = α.left ∨ z.re = α.right))) ∨
        ∃ u : Set.Icc (0 : ℝ) 1, α.path u = z := by
      rcases hzf with hfour | hzFR
      · rcases hfour with hthree | hzFB
        · rcases hthree with htwo | hzα
          · rcases htwo with hzFL | hzFA
            · left
              left
              exact ⟨(hFL hzFL).1, Or.inl (hFL hzFL).2⟩
            · left
              right
              exact ⟨(hFA hzFA).2, Or.inl (hFA hzFA).1⟩
          · right
            exact hzα
        · left
          right
          exact ⟨(hFB hzFB).2, Or.inr (hFB hzFB).1⟩
      · left
        left
        exact ⟨(hFR hzFR).1, Or.inr (hFR hzFR).2⟩
    have hgclass :
        ((z.re = β.left ∧ z.im ≤ 0) ∨
          (z.im = 0 ∧ β.right ≤ z.re) ∨
          (z.re = R ∧ 0 ≤ z.im)) ∨
        ∃ v : Set.Icc (0 : ℝ) 1, β.path v = z := by
      rcases hzg with hthree | hzGH
      · rcases hthree with htwo | hzGD
        · rcases htwo with hzGB | hzβ
          · left
            exact Or.inl (hGB hzGB)
          · right
            exact hzβ
        · left
          exact Or.inr (Or.inl (hGD hzGD))
      · left
        exact Or.inr (Or.inr (hGH hzGH))
    rcases hfclass with hfa | ⟨u, hu⟩
    · rcases hgclass with hga | ⟨v, hv⟩
      · exfalso
        rcases hfa with hbelow | hvertical
        · rcases hga with hbottom | hright | htop
          · rcases hbelow.2 with hleft | hright'
            · linarith
            · linarith
          · linarith
          · linarith
        · rcases hga with hbottom | hright | htop
          · rcases hvertical.2 with hleft | hright'
            · linarith
            · linarith
          · rcases hvertical.2 with hleft | hright'
            · linarith
            · linarith
          · rcases hvertical.2 with hleft | hright'
            · linarith
            · linarith
      · exfalso
        rcases hfa with hbelow | hvertical
        · have hnonneg := β.path_im_nonneg v
          rw [hv] at hnonneg
          linarith
        · have him : (β.path v).im ≤ 0 := by
            rw [hv]
            exact hvertical.1
          rcases β.re_eq_endpoint_of_im_nonpos v him with hend | hend
          · rw [hv] at hend
            rcases hvertical.2 with hleft | hright'
            · linarith
            · linarith
          · rw [hv] at hend
            rcases hvertical.2 with hleft | hright'
            · linarith
            · linarith
    · rcases hgclass with hga | ⟨v, hv⟩
      · exfalso
        rcases hga with hbottom | hright | htop
        · have him : (α.path u).im ≤ 0 := by
            rw [hu]
            exact hbottom.2
          rcases α.re_eq_endpoint_of_im_nonpos u him with hend | hend
          · rw [hu] at hend
            linarith
          · rw [hu] at hend
            linarith
        · have him : (α.path u).im ≤ 0 := by
            rw [hu]
            linarith
          rcases α.re_eq_endpoint_of_im_nonpos u him with hend | hend
          · rw [hu] at hend
            linarith
          · rw [hu] at hend
            linarith
        · have hzM : ‖α.path u‖ < M := hM _ (Or.inl ⟨u, rfl⟩)
          have habs : |(α.path u).re| < M :=
            lt_of_le_of_lt (Complex.abs_re_le_norm _) hzM
          have hrelt : (α.path u).re < M := (le_abs_self _).trans_lt habs
          rw [hu] at hrelt
          dsimp [R] at htop
          linarith
      · exact ⟨u, v, hu.trans hv.symm⟩
  obtain ⟨u, v, huv⟩ := horig
  have hu : u.1 = 0 ∨ u.1 = 1 → False := by
    intro huend
    rcases huend with hu0 | hu1
    · have hu' : u = ⟨0, by norm_num⟩ := Subtype.ext hu0
      have hαeq : α.path u = (α.left : ℂ) := by
        rw [hu']
        exact α.endpoint_zero
      have hvend := β.parameter_endpoint_of_im_nonpos v (by
        rw [← huv, hαeq]
        simp)
      rcases hvend with hv0 | hv1
      · have hv' : v = ⟨0, by norm_num⟩ := Subtype.ext hv0
        have hβeq : β.path v = (β.left : ℂ) := by
          rw [hv']
          exact β.endpoint_zero
        have hz : (α.left : ℂ) = (β.left : ℂ) := hαeq.symm.trans (huv.trans hβeq)
        have hre : α.left = β.left := by simpa using congrArg Complex.re hz
        exact (ne_of_lt halt.1) hre
      · have hv' : v = ⟨1, by norm_num⟩ := Subtype.ext hv1
        have hβeq : β.path v = (β.right : ℂ) := by
          rw [hv']
          exact β.endpoint_one
        have hz : (α.left : ℂ) = (β.right : ℂ) := hαeq.symm.trans (huv.trans hβeq)
        have hre : α.left = β.right := by simpa using congrArg Complex.re hz
        linarith
    · have hu' : u = ⟨1, by norm_num⟩ := Subtype.ext hu1
      have hαeq : α.path u = (α.right : ℂ) := by
        rw [hu']
        exact α.endpoint_one
      have hvend := β.parameter_endpoint_of_im_nonpos v (by
        rw [← huv, hαeq]
        simp)
      rcases hvend with hv0 | hv1
      · have hv' : v = ⟨0, by norm_num⟩ := Subtype.ext hv0
        have hβeq : β.path v = (β.left : ℂ) := by
          rw [hv']
          exact β.endpoint_zero
        have hz : (α.right : ℂ) = (β.left : ℂ) := hαeq.symm.trans (huv.trans hβeq)
        have hre : α.right = β.left := by simpa using congrArg Complex.re hz
        linarith
      · have hv' : v = ⟨1, by norm_num⟩ := Subtype.ext hv1
        have hβeq : β.path v = (β.right : ℂ) := by
          rw [hv']
          exact β.endpoint_one
        have hz : (α.right : ℂ) = (β.right : ℂ) := hαeq.symm.trans (huv.trans hβeq)
        have hre : α.right = β.right := by simpa using congrArg Complex.re hz
        exact (ne_of_lt halt.2.2) hre
  have hu0 : 0 < u.1 := lt_of_le_of_ne u.2.1 (fun h => hu (Or.inl h.symm))
  have hu1 : u.1 < 1 := lt_of_le_of_ne u.2.2 (fun h => hu (Or.inr h))
  have hvend : v.1 ≠ 0 ∧ v.1 ≠ 1 := by
    constructor
    · intro hv0
      have hv' : v = ⟨0, by norm_num⟩ := Subtype.ext hv0
      have hβeq : β.path v = (β.left : ℂ) := by
        rw [hv']
        exact β.endpoint_zero
      have hαend := α.parameter_endpoint_of_im_nonpos u (by
        rw [huv, hβeq]
        simp)
      exact hu hαend
    · intro hv1
      have hv' : v = ⟨1, by norm_num⟩ := Subtype.ext hv1
      have hβeq : β.path v = (β.right : ℂ) := by
        rw [hv']
        exact β.endpoint_one
      have hαend := α.parameter_endpoint_of_im_nonpos u (by
        rw [huv, hβeq]
        simp)
      exact hu hαend
  exact ⟨⟨u.1, hu0, hu1⟩,
    ⟨v.1, lt_of_le_of_ne v.2.1 (Ne.symm hvend.1), lt_of_le_of_ne v.2.2 hvend.2⟩, huv⟩

end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_cd24b4eac4f04f44a785831e4c5a0664.solution
    (α β : UpperCrosscut)
    (halt : (α.left < β.left ∧ β.left < α.right ∧ α.right < β.right) ∨
      (β.left < α.left ∧ α.left < β.right ∧ β.right < α.right)) :
    ∃ s t : Set.Ioo (0 : ℝ) 1,
      α.path ⟨s, s.2.1.le, s.2.2.le⟩ =
        β.path ⟨t, t.2.1.le, t.2.2.le⟩ := by
  rcases halt with h | h
  · exact upperCrosscuts_intersect_ordered α β h
  · obtain ⟨t, s, hts⟩ := upperCrosscuts_intersect_ordered β α h
    exact ⟨s, t, hts.symm⟩


