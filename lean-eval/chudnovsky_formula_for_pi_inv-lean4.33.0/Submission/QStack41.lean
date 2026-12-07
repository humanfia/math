module

import all Lean.Shell

public section

initialize
  Lean.Internal.setThreadStackSize
    (USize.ofNat (4 * 1024 * 1024 * 1024))
