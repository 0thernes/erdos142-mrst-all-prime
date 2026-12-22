/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 5/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_5 : List (Nat × Nat × List Part) := [
  (3, 7, [(0, 3, 1), (3, 1, 2), (4, 3, 1), (7, 1, 2), (8, 8, 1)]),
  (4, 9, [(0, 4, 1), (4, 1, 2), (5, 4, 1), (9, 1, 2), (10, 6, 1)]),
  (7, 11, [(12, 4, 1), (11, 1, 2), (8, 3, 1), (7, 1, 2), (0, 7, 1)]),
  (1, 7, [(8, 8, 1), (7, 1, 2), (2, 5, 1), (1, 1, 2), (0, 1, 1)]),
  (8, 8, [(9, 7, 1), (8, 1, 3), (0, 8, 1)]),
  (0, 7, [(8, 8, 1), (7, 1, 2), (1, 6, 1), (0, 1, 2)])
]

theorem shard_5_ok : checkBatch 17 shard_5 = true := by decide +kernel

end MRST.Cert17
