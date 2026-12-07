import Submission.Obl.Piccirillo__shearedBandToGrid.Charts

namespace Submission.Obl.Piccirillo__shearedBandToGrid

open Set AffineMap Submission.Lib.KirbyBands

structure Weights where
  a : ℚ
  b : ℚ
  c : ℚ

def Weights.blend (w : Weights) {E : Type*} [AddCommGroup E] [Module ℚ E] (a b c : E) :=
  w.a • a + w.b • b + w.c • c

def Weights.onFace (w : Weights) {E : Type*} [AddCommGroup E] [Module ℚ E] (f : Face) (v : ℕ → E) :=
  w.blend (v f.a) (v f.b) (v f.c)

def Weights.total (w : Weights) := w.a+w.b+w.c

theorem Weights.affine (w : Weights) (hw : w.total = 1)
    {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    (A : E →ᵃ[ℚ] F) (a b c : E) : A (w.blend a b c) = w.blend (A a) (A b) (A c) := by
  rw [A.decomp]
  simp only [Pi.add_apply,Weights.blend,map_add,map_smul,smul_add]
  unfold Weights.total at hw
  linear_combination (norm := module) -congrArg (fun t : ℚ => t • A 0) hw

theorem Weights.exists_onFace {p : ℕ → Plane} {f : Face} {x : Plane} (hx : x ∈ f.region p) :
    ∃ w : Weights, 0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.total = 1 ∧ w.onFace f p = x := by
  let S : Set Plane := {x | ∃ w : Weights, 0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.total = 1 ∧ w.onFace f p = x}
  apply f.hull_le (S := S) _ _ hx
  · intro x hx y hy u v hu hv hs
    obtain ⟨a,ha,hb,hc,h1,rfl⟩ := hx
    obtain ⟨b,ka,kb,kc,k1,rfl⟩ := hy
    refine ⟨⟨u*a.a+v*b.a,u*a.b+v*b.b,u*a.c+v*b.c⟩,by positivity,by positivity,by positivity,?_,?_⟩
    · unfold Weights.total at *
      dsimp
      linear_combination u*h1+v*k1+hs
    · simp only [Weights.onFace,Weights.blend]
      module
  · intro i hi
    simp only [Face.ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨⟨1,0,0⟩,by decide,by decide,by decide,by simp [total],by simp [onFace,blend]⟩
    · exact ⟨⟨0,1,0⟩,by decide,by decide,by decide,by simp [total],by simp [onFace,blend]⟩
    · exact ⟨⟨0,0,1⟩,by decide,by decide,by decide,by simp [total],by simp [onFace,blend]⟩

theorem Weights.chart {fs p} (reg : RegularFaces p fs) (q) {f : Face} (hf : f ∈ fs)
    (w : Weights) (hw : w.total = 1) :
    f.chart p q (w.onFace f p) = w.onFace f q := by
  rw [onFace,w.affine hw]
  simp [Face.chart_at reg q hf (show f.a ∈ f.ids by simp [Face.ids]),
    Face.chart_at reg q hf (show f.b ∈ f.ids by simp [Face.ids]),
    Face.chart_at reg q hf (show f.c ∈ f.ids by simp [Face.ids]),onFace]

def Weights.central (w : Weights) (t : ℚ) : Weights :=
  ⟨(1-t)*w.a+t/3,(1-t)*w.b+t/3,(1-t)*w.c+t/3⟩

theorem Weights.central_zero (w : Weights) : w.central 0 = w := by
  cases w; simp [central]

theorem Weights.central_total {w : Weights} (h : w.total = 1) (t : ℚ) : (w.central t).total = 1 := by
  unfold central total at *
  dsimp
  linear_combination (1-t)*h

theorem Weights.central_pos {w : Weights} (ha : 0 ≤ w.a) (hb : 0 ≤ w.b) (hc : 0 ≤ w.c)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1) :
    0 < (w.central t).a ∧ 0 < (w.central t).b ∧ 0 < (w.central t).c := by
  have : 0 < 1-t := sub_pos.mpr ht'
  dsimp [central]
  exact ⟨by positivity,by positivity,by positivity⟩

end Submission.Obl.Piccirillo__shearedBandToGrid
