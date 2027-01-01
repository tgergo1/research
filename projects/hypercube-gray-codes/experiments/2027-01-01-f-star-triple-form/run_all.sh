#!/bin/sh
# Regenerates the recorded outputs of this directory (a few minutes; Python 3 standard library).
set -e
cd "$(dirname "$0")"

python3 sdcode.py > selftest.txt

{
python3 five_types.py 4 1 6 30 0 e8,i2x4
python3 five_types.py 4 5 4 40 4
python3 five_types.py 6 2 6 20 0 d12,i2+i2+e8,i2x6
python3 five_types.py 6 6 6 30 4
python3 five_types.py 8 3 6 10 4 d16,e8+e8,i2+e7e7,i2+i2+d12,i2x4+e8
python3 five_types.py 8 7 8 10 0
python3 five_types.py 10 4 4 4 4 d20,e8+d12,i2x3+e7e7,i2+i2+d16
python3 five_types.py 10 8 4 4 0
python3 five_types.py 12 5 2 3 4 golay,d24,e8+e8+e8,d12+d12
} > five_types.txt

{
python3 triple_form.py 4 1 4 0 e8,i2x4
python3 triple_form.py 6 2 6 0 d12,i2+i2+e8,i2x6
python3 triple_form.py 6 6 6 4
python3 triple_form.py 8 3 6 4 d16,e8+e8,i2+e7e7,i2+i2+d12
python3 triple_form.py 8 7 8 0
python3 triple_form.py 10 4 4 4 d20,e8+d12,i2x3+e7e7,i2+i2+d16
python3 triple_form.py 10 8 4 0
python3 triple_form.py 12 5 2 4 golay,d24,e8+e8+e8,d12+d12
} > triple_form.txt

{
python3 bordered.py 6 2 6 10 3 0 d12,i2+i2+e8,i2x6
python3 bordered.py 6 6 6 10 3 4
python3 bordered.py 8 3 6 6 2 4 d16,e8+e8,i2+e7e7,i2+i2+d12
python3 bordered.py 8 7 8 6 2 0
python3 bordered.py 10 4 3 4 1 4 d20,e8+d12,i2x3+e7e7
python3 bordered.py 10 8 3 4 1 0
python3 bordered.py 12 5 1 2 1 4 golay,d24,d12+d12
} > bordered.txt

{
python3 chain.py 6 2 6 20 0 d12,i2+i2+e8,i2x6
python3 chain.py 6 6 6 30 4
python3 chain.py 8 3 6 8 4 d16,e8+e8,i2+e7e7,i2+i2+d12
python3 chain.py 8 7 8 8 0
python3 chain.py 10 4 3 4 4 d20,e8+d12,i2x3+e7e7
python3 chain.py 10 8 3 4 0
python3 chain.py 12 5 1 2 4 golay,d24,d12+d12
} > chain.txt

python3 exhaustive12.py 2000 > exhaustive12.txt
