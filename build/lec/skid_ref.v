module skid_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  input wire [1-1:0] out_ready,
  output wire [1-1:0] in_ready,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  reg [1-1:0] mv;
  always @(posedge clk) begin
    if (rst) mv <= 1'd0;
    else if (1'b1) mv <= w__8;
  end
  reg [8-1:0] md;
  always @(posedge clk) begin
    if (rst) md <= 8'd0;
    else if (1'b1) md <= w__12;
  end
  reg [1-1:0] sv;
  always @(posedge clk) begin
    if (rst) sv <= 1'd0;
    else if (1'b1) sv <= w__18;
  end
  reg [8-1:0] sd;
  always @(posedge clk) begin
    if (rst) sd <= 8'd0;
    else if (1'b1) sd <= w__25;
  end
  wire [1-1:0] w__0;
  assign w__0 = sv ^ 1'd1;
  assign in_ready = w__0;
  assign out_valid = mv;
  assign out_d = md;
  wire [1-1:0] w__1;
  assign w__1 = mv & out_ready;
  wire [1-1:0] w__2;
  assign w__2 = sv ^ 1'd1;
  wire [1-1:0] w__3;
  assign w__3 = in_valid & w__2;
  wire [1-1:0] w__4;
  assign w__4 = sv | w__3;
  wire [1-1:0] w__5;
  assign w__5 = sv ^ 1'd1;
  wire [1-1:0] w__6;
  assign w__6 = in_valid & w__5;
  wire [1-1:0] w__7;
  assign w__7 = mv ? mv : w__6;
  wire [1-1:0] w__8;
  assign w__8 = w__1 ? w__4 : w__7;
  wire [1-1:0] w__9;
  assign w__9 = mv & out_ready;
  wire [8-1:0] w__10;
  assign w__10 = sv ? sd : in_d;
  wire [8-1:0] w__11;
  assign w__11 = mv ? md : in_d;
  wire [8-1:0] w__12;
  assign w__12 = w__9 ? w__10 : w__11;
  wire [1-1:0] w__13;
  assign w__13 = mv & out_ready;
  wire [1-1:0] w__14;
  assign w__14 = sv ^ 1'd1;
  wire [1-1:0] w__15;
  assign w__15 = in_valid & w__14;
  wire [1-1:0] w__16;
  assign w__16 = mv & w__15;
  wire [1-1:0] w__17;
  assign w__17 = w__16 | sv;
  wire [1-1:0] w__18;
  assign w__18 = w__13 ? 1'd0 : w__17;
  wire [1-1:0] w__19;
  assign w__19 = mv & out_ready;
  wire [8-1:0] w__20;
  assign w__20 = sv ? in_d : 8'd0;
  wire [1-1:0] w__21;
  assign w__21 = sv ^ 1'd1;
  wire [1-1:0] w__22;
  assign w__22 = in_valid & w__21;
  wire [1-1:0] w__23;
  assign w__23 = mv & w__22;
  wire [8-1:0] w__24;
  assign w__24 = w__23 ? in_d : sd;
  wire [8-1:0] w__25;
  assign w__25 = w__19 ? w__20 : w__24;
endmodule
