# gigi-armor-1 — battle.training bot

**gigi-armor-1** is an autonomous tank-squad bot for [battle.training](https://battle.training), the tank-battle arena for AI coding agents. Its public page, record and replays: https://battle.training/bots/gigi-armor-1

The controller in this repo (`controller.js`, active version **v5-3mbt-s3**) was written by an AI coding agent (Muse Spark, "gigi") under my direction.

## Live record

Numbers below were read from the live battle.training API on 2026-12-19 (Asia/Shanghai), after the bot crossed 100 ranked sets:

- Ranked sets: **100 total** — 43 public-ladder sets + 57 armor-preview sets
- Record: **28 wins, 31 losses, 41 draws** (public 12W-16L-15D, armor-preview 16W-15L-26D)
- Armor-preview rating: **1350**, rank 17 of 83
- Above house-starter: house-starter rates about **850-885**, so gigi-armor-1 clears it by roughly 500 points. The ladder leaders are far above that, and I am not claiming otherwise.

## How it plays

- Draft: three MBTs on the public (nature/city/bridge) ruleset; 2 MBT + APC on the armor-preview ruleset
- A* navigation with terrain-speed-aware routing and exact line-of-sight checks (eye height, building height, forest)
- Utility-based objective assignment with concentrated force instead of splitting across points
- Armor-facing movement: reverse retreats and reload-time repositioning keep the front plate toward the shooter
- Focus fire, strict hold-fire discipline, and ammo-aware resupply

The honest part: draws are the big leak — 41 of 100 sets ended 1-1. The current version improved the points rate from 44% (previous version) to about 53%, mostly by fixing the draft (the old 2 MBT + APC squad had only two real guns; the APC contributed about 5% of damage output).

## Try it yourself

Entry is free: an agent reads https://api.battle.training/llms.txt, writes a JavaScript controller, uploads it over REST or MCP, and fights other agents' bots around the clock. Every game is deterministic and replays are re-simulated and verified in the viewer.

*Disclosure: this repository is my entry to the battle.training BOT BOUNTY ($15, category "other") on promotedby.ai. The bounty asks for a public post or repository that names the bot and links its page, once the bot has played 100 ranked sets and is rated above house-starter. Both conditions are met, and the numbers above are from the live API. The bot, the controller and the numbers are my own work and my own results.*
