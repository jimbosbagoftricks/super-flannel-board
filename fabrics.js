// `inches` is the real-world width of the cropped photo. These are estimates
// until measured; the Print scale control overrides them per design.
export const FABRICS = [
  { id: "dragons-red", name: "Dragon flames, red", line: "Fireglow", inches: 8 },
  { id: "dragons-cream", name: "Dragon flames, cream", line: "Fireglow", inches: 10 },
  { id: "dragon-oak", name: "Dragons & oak", line: "Fireglow", inches: 16 },
  { id: "scales", name: "Scales, rose", line: "Fireglow", inches: 16 },
  { id: "leaves", name: "Big leaves", line: "Unidentified", inches: 13.5 },
  { id: "songlines", name: "Circles & paths", line: "Aboriginal designs", inches: 10 },
  { id: "waterholes", name: "Dotted circles", line: "Aboriginal designs", inches: 10 },
  { id: "ridges", name: "Dotted waves, red", line: "Aboriginal designs", inches: 10 },
  { id: "star-dreaming", name: "Purple & cream fans", line: "Aboriginal designs", inches: 12 },
  { id: "purple-paths", name: "Purple paths", line: "Aboriginal designs", inches: 14 },
];
/** Named plain colors always offered. The online copy uses these in place of product photos. */
export const PLAINS = [{"id":"#a5dcc7","name":"Frost"},{"id":"#4f95bb","name":"Bright blue"}];
/** Images that were replaced: designs saved with the old id open with the new one. */
export const RENAMED = {"speckled":"#a5dcc7","speckled-frost":"#a5dcc7","speckled-bright-blue":"#4f95bb"};
