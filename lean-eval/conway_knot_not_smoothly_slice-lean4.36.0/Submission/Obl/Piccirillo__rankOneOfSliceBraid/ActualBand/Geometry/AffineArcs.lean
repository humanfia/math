-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/AffineArcs.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/AffineArcs.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.PolygonalPieces

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs

open Set Function
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Pieces.map_line {a b : ℝ} {f : ℝ → E} (p : Pieces a b f) (g : E → F)
    (aff : ∀ (x y : E) (t : ℝ), g (AffineMap.lineMap x y t) = AffineMap.lineMap (g x) (g y) t) :
    Pieces a b (g ∘ f) := by
  classical
  obtain ⟨S,hS⟩ := p
  let coeff (p : E × E) := (g p.1,g (p.1+p.2)-g p.1)
  refine ⟨S.image coeff,fun t ht => ?_⟩
  obtain ⟨p,hp,eq⟩ := hS t ht
  refine ⟨coeff p,Finset.mem_image_of_mem _ hp,?_⟩
  change g (f t) = _
  rw [eq,show formula p t = AffineMap.lineMap p.1 (p.1+p.2) t by
    rw [AffineMap.lineMap_apply_module]; dsimp [formula]; module,aff,AffineMap.lineMap_apply_module]
  dsimp [coeff,formula]
  module

theorem Pieces.retime {a b l r : ℝ} {f : ℝ → E} (hf : Pieces a b f) (c v : ℝ)
    (into : MapsTo (fun t : ℝ => c+v*t) (Icc l r) (Icc a b)) :
    Pieces l r (fun t => f (c+v*t)) := by
  classical
  obtain ⟨S,hS⟩ := hf
  let coeff (p : E × E) := (p.1+c • p.2,v • p.2)
  refine ⟨S.image coeff,fun t ht => ?_⟩
  obtain ⟨p,hp,eq⟩ := hS _ (into ht)
  refine ⟨coeff p,Finset.mem_image_of_mem _ hp,?_⟩
  change f (c+v*t) = _
  change f (c+v*t) = formula p (c+v*t) at eq
  rw [eq]
  dsimp [coeff,formula]
  module

theorem Pieces.congr_on {a b : ℝ} {f g : ℝ → E} (p : Pieces a b f) (h : EqOn g f (Icc a b)) :
    Pieces a b g := by
  obtain ⟨S,hS⟩ := p
  exact ⟨S,fun t ht => h ht ▸ hS t ht⟩

theorem line_pieces (x y : E) (a b : ℝ) : Pieces a b (AffineMap.lineMap x y) := by
  classical
  refine ⟨{(x,y-x)},fun t _ => ⟨(x,y-x),by simp,?_⟩⟩
  rw [AffineMap.lineMap_apply_module]
  dsimp [formula]
  module


end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs
