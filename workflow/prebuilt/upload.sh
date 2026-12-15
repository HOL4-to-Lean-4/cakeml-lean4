#!/bin/bash
# Upload /root/prebuilt/release/* as a release of the private raw repository.
#   GH_TOKEN=... bash upload.sh [TAG]
# Why the raw repository: it is private (the tree is large and only the project uses it) and gh api reaches its
# release assets from the cloud containers (checked 27 Nov).
set -euo pipefail
REPO=HOL4-to-Lean-4/candle-hol4-lean4-raw
TAG=${1:-prebuilt-hol5da890e-cakeml080a3bd}
OUT=/root/prebuilt/release
: "${GH_TOKEN:?set GH_TOKEN}"
command -v gh >/dev/null || { (type -p wget >/dev/null || apt-get install -y wget) && mkdir -p -m 755 /etc/apt/keyrings \
  && wget -qO- https://cli.github.com/packages/githubcli-archive-keyring.gpg > /etc/apt/keyrings/githubcli-archive-keyring.gpg \
  && echo "deb [arch=$(dpkg --print-architecture) signed-by=/etc/apt/keyrings/githubcli-archive-keyring.gpg] https://cli.github.com/packages stable main" > /etc/apt/sources.list.d/github-cli.list \
  && apt-get update -qq && apt-get install -y gh >/dev/null; }
NOTES="HOL4 5da890e7 + CakeML 080a3bd, built at /root/upstream with Poly/ML 5.9.2: every script of cakeml-lean4 manifest/milestone1..26/theories.tsv.
Restore: bash cakeml-lean4/workflow/prebuilt/restore_prebuilt.sh $TAG
$(cat $OUT/PREBUILT.json)"
gh release view "$TAG" -R $REPO >/dev/null 2>&1 || gh release create "$TAG" -R $REPO --title "$TAG" --notes "$NOTES"
gh release upload "$TAG" -R $REPO --clobber $OUT/*
gh release view "$TAG" -R $REPO
