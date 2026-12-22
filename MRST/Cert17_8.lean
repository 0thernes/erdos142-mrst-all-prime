/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 8/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_8 : List (Nat × Nat × List Part) := [
  (2, 10, [(0, 2, 1), (2, 1, 2), (3, 7, 1), (10, 1, 2), (11, 5, 1)]),
  (3, 10, [(0, 3, 1), (3, 1, 2), (4, 6, 1), (10, 1, 2), (11, 5, 1)]),
  (7, 10, [(11, 5, 1), (10, 1, 2), (8, 2, 1), (7, 1, 2), (0, 7, 1)]),
  (6, 12, [(13, 3, 1), (12, 1, 2), (7, 5, 1), (6, 1, 2), (0, 6, 1)]),
  (6, 15, [(0, 6, 1), (6, 1, 2), (7, 8, 1), (15, 1, 2)])
]

theorem shard_8_ok : checkBatch 17 shard_8 = true := by decide +kernel

end MRST.Cert17
