module
public import TrackBatch.ColumnB00
import all TrackBatch.ColumnB00
public import TrackBatch.ColumnB05
import all TrackBatch.ColumnB05
public import TrackBatch.ColumnB10
import all TrackBatch.ColumnB10
public import TrackBatch.ColumnB15
import all TrackBatch.ColumnB15
public import TrackBatch.ColumnB20
import all TrackBatch.ColumnB20
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace TrackBatch.Columns
noncomputable def tableB :=
  (group 0 rowsB0 ++
  (group 1 rowsB1 ++
  (group 2 rowsB2 ++
  (group 3 rowsB3 ++
  (group 4 rowsB4 ++
  (group 5 rowsB5 ++
  (group 6 rowsB6 ++
  (group 7 rowsB7 ++
  (group 8 rowsB8 ++
  (group 9 rowsB9 ++
  (group 10 rowsB10 ++
  (group 11 rowsB11 ++
  (group 12 rowsB12 ++
  (group 13 rowsB13 ++
  (group 14 rowsB14 ++
  (group 15 rowsB15 ++
  (group 16 rowsB16 ++
  (group 17 rowsB17 ++
  (group 18 rowsB18 ++
  (group 19 rowsB19 ++
  (group 20 rowsB20 ++
  ([] : List (List Row)))))))))))))))))))))))
theorem indexedB : Indexed false tableB :=
  indexed_of_chunks
  (@consChunks false 0 20 _ _ lineB0
  (@consChunks false 1 19 _ _ lineB1
  (@consChunks false 2 18 _ _ lineB2
  (@consChunks false 3 17 _ _ lineB3
  (@consChunks false 4 16 _ _ lineB4
  (@consChunks false 5 15 _ _ lineB5
  (@consChunks false 6 14 _ _ lineB6
  (@consChunks false 7 13 _ _ lineB7
  (@consChunks false 8 12 _ _ lineB8
  (@consChunks false 9 11 _ _ lineB9
  (@consChunks false 10 10 _ _ lineB10
  (@consChunks false 11 9 _ _ lineB11
  (@consChunks false 12 8 _ _ lineB12
  (@consChunks false 13 7 _ _ lineB13
  (@consChunks false 14 6 _ _ lineB14
  (@consChunks false 15 5 _ _ lineB15
  (@consChunks false 16 4 _ _ lineB16
  (@consChunks false 17 3 _ _ lineB17
  (@consChunks false 18 2 _ _ lineB18
  (@consChunks false 19 1 _ _ lineB19
  (@consChunks false 20 0 _ _ lineB20
  (emptyChunks false 21))))))))))))))))))))))
#print axioms TrackBatch.Columns.indexedB
end TrackBatch.Columns
