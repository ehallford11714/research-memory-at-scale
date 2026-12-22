#!/bin/sh
set -eu
for pass in 1 2; do
  xelatex -halt-on-error -interaction=nonstopmode -jobname=Reasoning-Memory-at-Scale article.tex > build.log || { tail -35 build.log; exit 1; }
done
