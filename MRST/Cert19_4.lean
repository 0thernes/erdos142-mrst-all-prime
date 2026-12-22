/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 4/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_4 : List (Nat × Nat × List Part) := [
  (3, 12, [(0, 3, 1), (3, 1, 2), (4, 8, 1), (12, 1, 2), (13, 5, 1)]),
  (7, 11, [(12, 6, 1), (11, 1, 2), (8, 3, 1), (7, 1, 2), (0, 7, 1)]),
  (6, 13, [(14, 4, 1), (13, 1, 2), (7, 6, 1), (6, 1, 2), (0, 6, 1)]),
  (1, 9, [(10, 8, 1), (9, 1, 2), (2, 7, 1), (1, 1, 2), (0, 1, 1)])
]

theorem shard_4_ok : checkBatch 19 shard_4 = true := by decide +kernel

end MRST.Cert19
