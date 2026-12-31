import Aperanton.HopfLiouvilleBianchi4D

open Aperanton.HopfLiouvilleBianchi4D

-- Forgery F-ST1: Claiming antipode Ric_BE at r = 60 equals +1/2 via rfl -> Type mismatch
theorem forged_antipode_pos_at_60 : ricciBESU2 60 (-1) = 1 / 2 := rfl
