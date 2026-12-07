import Mathlib.Data.List.DropRight

namespace Geometry.Equichordal

/-- The finite signed word after deleting all terminal principal signs. -/
def fanWordCore (w : List Bool) : List Bool := w.rdropWhile Bool.not

end Geometry.Equichordal
