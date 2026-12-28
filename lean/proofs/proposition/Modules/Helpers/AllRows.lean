import Helpers.Check000
import Helpers.Check009
import Helpers.Check018
import Helpers.Check027
import Helpers.Check036
import Helpers.Check045
import Helpers.Check054
import Helpers.Check063
import Helpers.Check072
import Helpers.Check081
import Helpers.Check090
import Helpers.Check099
import Helpers.Check108
import Helpers.Check117
import Helpers.Check126
import Helpers.Check135
import Helpers.Check144
import Helpers.Check153
import Helpers.Check162
import Helpers.Check171
import Helpers.Check180
import Helpers.Check189
import Helpers.Check198
import Helpers.Check207
import Helpers.Check216
import Helpers.Check225
import Helpers.Check234
import Helpers.Check243
import Helpers.Check252
import Helpers.Check261
import Helpers.Check270
import Helpers.Check279
import Helpers.Check288
import Helpers.Check297
import Helpers.Check306
import Helpers.Check315
import Helpers.Check324
import Helpers.Check333
import Helpers.Check342
import Helpers.Check351
import Helpers.Check360
import Helpers.Check369
import Helpers.Check378
import Helpers.Check387
import Helpers.Check396
import Helpers.Check405
import Helpers.Check414
import Helpers.Check423
import Helpers.Check432
import Helpers.Check441
import Helpers.Check450
import Helpers.Check459
import Helpers.Check468
import Helpers.Check477
import Helpers.Check486
import Helpers.Check495
import Helpers.Check504
import Helpers.Check513
import Helpers.Check522
import Helpers.Check531
namespace Six
lemma allCovered {s : List Idx} (hs : AllGood s) (he : List.finRange 539 = s) :
    ∀ i, Good i := by
  intro i
  apply hs
  rw [← he]
  exact List.mem_finRange i

theorem allRows : ∀ i : Idx, Good i := by
  have hs := allAppend rows0 (allAppend rows9 (allAppend rows18 (allAppend rows27 (allAppend rows36 (allAppend rows45 (allAppend rows54 (allAppend rows63 (allAppend rows72 (allAppend rows81 (allAppend rows90 (allAppend rows99 (allAppend rows108 (allAppend rows117 (allAppend rows126 (allAppend rows135 (allAppend rows144 (allAppend rows153 (allAppend rows162 (allAppend rows171 (allAppend rows180 (allAppend rows189 (allAppend rows198 (allAppend rows207 (allAppend rows216 (allAppend rows225 (allAppend rows234 (allAppend rows243 (allAppend rows252 (allAppend rows261 (allAppend rows270 (allAppend rows279 (allAppend rows288 (allAppend rows297 (allAppend rows306 (allAppend rows315 (allAppend rows324 (allAppend rows333 (allAppend rows342 (allAppend rows351 (allAppend rows360 (allAppend rows369 (allAppend rows378 (allAppend rows387 (allAppend rows396 (allAppend rows405 (allAppend rows414 (allAppend rows423 (allAppend rows432 (allAppend rows441 (allAppend rows450 (allAppend rows459 (allAppend rows468 (allAppend rows477 (allAppend rows486 (allAppend rows495 (allAppend rows504 (allAppend rows513 (allAppend rows522 (allAppend rows531 (allNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  apply allCovered hs
  decide +kernel
end Six
