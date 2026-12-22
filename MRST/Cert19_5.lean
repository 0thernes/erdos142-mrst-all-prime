/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 5/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_5 : List (Nat × Nat × List Part) := [
  (3, 11, [(0, 3, 1), (3, 1, 2), (4, 7, 1), (11, 1, 2), (12, 6, 1)]),
  (6, 14, [(15, 3, 1), (14, 1, 2), (7, 7, 1), (6, 1, 2), (0, 6, 1)]),
  (6, 11, [(12, 6, 1), (11, 1, 2), (7, 4, 1), (6, 1, 2), (0, 6, 1)]),
  (1, 10, [(11, 7, 1), (10, 1, 2), (2, 8, 1), (1, 1, 2), (0, 1, 1)])
]

theorem shard_5_ok : checkBatch 19 shard_5 = true := by decide +kernel

end MRST.Cert19
