#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
export TZ=UTC LC_ALL=C.UTF-8 SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -output-directory=.build manuscript.tex > ".build/pass-$pass.txt"
done
cmp .build/manuscript.pdf Boundary.pdf
echo "Rebuilt PDF matches."
