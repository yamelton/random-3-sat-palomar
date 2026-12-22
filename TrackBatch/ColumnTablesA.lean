module
public import TrackBatch.ColumnA00
import all TrackBatch.ColumnA00
public import TrackBatch.ColumnA03
import all TrackBatch.ColumnA03
public import TrackBatch.ColumnA06
import all TrackBatch.ColumnA06
public import TrackBatch.ColumnA09
import all TrackBatch.ColumnA09
public import TrackBatch.ColumnA12
import all TrackBatch.ColumnA12
public import TrackBatch.ColumnA15
import all TrackBatch.ColumnA15
public import TrackBatch.ColumnA18
import all TrackBatch.ColumnA18
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace TrackBatch.Columns
noncomputable def tableA :=
  (group 0 rowsA0 ++
  (group 1 rowsA1 ++
  (group 2 rowsA2 ++
  (group 3 rowsA3 ++
  (group 4 rowsA4 ++
  (group 5 rowsA5 ++
  (group 6 rowsA6 ++
  (group 7 rowsA7 ++
  (group 8 rowsA8 ++
  (group 9 rowsA9 ++
  (group 10 rowsA10 ++
  (group 11 rowsA11 ++
  (group 12 rowsA12 ++
  (group 13 rowsA13 ++
  (group 14 rowsA14 ++
  (group 15 rowsA15 ++
  (group 16 rowsA16 ++
  (group 17 rowsA17 ++
  (group 18 rowsA18 ++
  (group 19 rowsA19 ++
  (group 20 rowsA20 ++
  ([] : List (List Row)))))))))))))))))))))))
theorem indexedA : Indexed true tableA :=
  indexed_of_chunks
  (@consChunks true 0 20 _ _ lineA0
  (@consChunks true 1 19 _ _ lineA1
  (@consChunks true 2 18 _ _ lineA2
  (@consChunks true 3 17 _ _ lineA3
  (@consChunks true 4 16 _ _ lineA4
  (@consChunks true 5 15 _ _ lineA5
  (@consChunks true 6 14 _ _ lineA6
  (@consChunks true 7 13 _ _ lineA7
  (@consChunks true 8 12 _ _ lineA8
  (@consChunks true 9 11 _ _ lineA9
  (@consChunks true 10 10 _ _ lineA10
  (@consChunks true 11 9 _ _ lineA11
  (@consChunks true 12 8 _ _ lineA12
  (@consChunks true 13 7 _ _ lineA13
  (@consChunks true 14 6 _ _ lineA14
  (@consChunks true 15 5 _ _ lineA15
  (@consChunks true 16 4 _ _ lineA16
  (@consChunks true 17 3 _ _ lineA17
  (@consChunks true 18 2 _ _ lineA18
  (@consChunks true 19 1 _ _ lineA19
  (@consChunks true 20 0 _ _ lineA20
  (emptyChunks true 21))))))))))))))))))))))
#print axioms TrackBatch.Columns.indexedA
end TrackBatch.Columns
