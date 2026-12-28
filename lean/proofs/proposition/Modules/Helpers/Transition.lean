import Helpers.MoveRanges3

namespace Six.Moves

theorem allRows : GoodRange 0 539 :=
  (join 269 (join 134 (join 67 (join 33 (join 16 (join 8 range_0
  range_8)
  (join 24 range_16
  (join 28 range_24
  range_28)))
  (join 50 (join 41 range_33
  (join 45 range_41
  range_45))
  (join 58 range_50
  (join 62 range_58
  range_62))))
  (join 100 (join 83 (join 75 range_67
  range_75)
  (join 91 range_83
  (join 95 range_91
  range_95)))
  (join 117 (join 108 range_100
  (join 112 range_108
  range_112))
  (join 125 range_117
  (join 129 range_125
  range_129)))))
  (join 201 (join 167 (join 150 (join 142 range_134
  range_142)
  (join 158 range_150
  (join 162 range_158
  range_162)))
  (join 184 (join 175 range_167
  (join 179 range_175
  range_179))
  (join 192 range_184
  (join 196 range_192
  range_196))))
  (join 235 (join 218 (join 209 range_201
  (join 213 range_209
  range_213))
  (join 226 range_218
  (join 230 range_226
  range_230)))
  (join 252 (join 243 range_235
  (join 247 range_243
  range_247))
  (join 260 range_252
  (join 264 range_260
  range_264))))))
  (join 404 (join 336 (join 302 (join 285 (join 277 range_269
  range_277)
  (join 293 range_285
  (join 297 range_293
  range_297)))
  (join 319 (join 310 range_302
  (join 314 range_310
  range_314))
  (join 327 range_319
  (join 331 range_327
  range_331))))
  (join 370 (join 353 (join 344 range_336
  (join 348 range_344
  range_348))
  (join 361 range_353
  (join 365 range_361
  range_365)))
  (join 387 (join 378 range_370
  (join 382 range_378
  range_382))
  (join 395 range_387
  (join 399 range_395
  range_399)))))
  (join 471 (join 437 (join 420 (join 412 range_404
  range_412)
  (join 428 range_420
  (join 432 range_428
  range_432)))
  (join 454 (join 445 range_437
  (join 449 range_445
  range_449))
  (join 462 range_454
  (join 466 range_462
  range_466))))
  (join 505 (join 488 (join 479 range_471
  (join 483 range_479
  range_483))
  (join 496 range_488
  (join 500 range_496
  range_500)))
  (join 522 (join 513 range_505
  (join 517 range_513
  range_517))
  (join 530 range_522
  (join 534 range_530
  range_534)))))))

end Six.Moves

namespace Six

theorem transitions (i : Idx) (z : V) (h : Allowed (reprB i) z) :
    ∃ j : Idx, ∃ P : Change, ∀ x, addMark (reprB i) z x = reprB j (P.point x) :=
  Moves.allRows i (Nat.zero_le _) i.isLt z h



end Six
