/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 8/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_8 : List (Nat × Nat × List Part) := [
  (4, 12, [(0, 4, 1), (4, 1, 2), (5, 7, 1), (12, 1, 2), (13, 5, 1)]),
  (5, 14, [(15, 3, 1), (14, 1, 2), (6, 8, 1), (5, 1, 2), (0, 5, 1)]),
  (5, 12, [(13, 5, 1), (12, 1, 2), (6, 6, 1), (5, 1, 2), (0, 5, 1)]),
  (7, 9, [(10, 8, 1), (9, 1, 2), (8, 1, 1), (7, 1, 2), (0, 7, 1)])
]

theorem shard_8_ok : checkBatch 19 shard_8 = true := by decide +kernel

end MRST.Cert19
