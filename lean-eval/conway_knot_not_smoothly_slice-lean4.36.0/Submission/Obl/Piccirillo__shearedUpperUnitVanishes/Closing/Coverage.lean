-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Coverage.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.CheckedShapes
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cover00 : witness00.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover01 : witness01.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover02 : witness02.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover03 : witness03.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover04 : witness04.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover05 : witness05.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover06 : witness06.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover07 : witness07.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover08 : witness08.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover09 : witness09.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover10 : witness10.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover11 : witness11.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover12 : witness12.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover13 : witness13.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover14 : witness14.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover15 : witness15.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover16 : witness16.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover17 : witness17.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover18 : witness18.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

private theorem cover19 : witness19.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  decide +kernel

theorem primitive_covered : primitive.all
    (fun t => rowCovered checkedShapes 12 leftTable.disk rightTable.disk 1 t.1) = true := by
  simp only [primitive, List.all_append,
    cover00, cover01, cover02, cover03, cover04,
    cover05, cover06, cover07, cover08, cover09,
    cover10, cover11, cover12, cover13, cover14,
    cover15, cover16, cover17, cover18, cover19, Bool.and_self]

theorem mark_covered : markCovered checkedShapes 12 leftTable.disk rightTable.disk 1 = true := by
  decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
