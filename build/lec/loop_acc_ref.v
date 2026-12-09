module loop_acc_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] x,
  output wire [1-1:0] done,
  output wire [8-1:0] acc_out
);
  reg [8-1:0] acc_r;
  always @(posedge clk) begin
    if (rst) acc_r <= 8'd0;
    else if (w__2) acc_r <= w__0;
  end
  reg [4-1:0] cnt_r;
  always @(posedge clk) begin
    if (rst) cnt_r <= 4'd0;
    else if (w__5) cnt_r <= w__3;
  end
  reg [1-1:0] done_r;
  always @(posedge clk) begin
    if (rst) done_r <= 1'd0;
    else if (1'b1) done_r <= w__8;
  end
  assign done = done_r;
  assign acc_out = acc_r;
  wire [8-1:0] w__0;
  assign w__0 = acc_r + x;
  wire [1-1:0] w__1;
  assign w__1 = cnt_r < 4'd10;
  wire [1-1:0] w__2;
  assign w__2 = done_r ? 1'd0 : w__1;
  wire [4-1:0] w__3;
  assign w__3 = cnt_r + 4'd1;
  wire [1-1:0] w__4;
  assign w__4 = cnt_r < 4'd10;
  wire [1-1:0] w__5;
  assign w__5 = done_r ? 1'd0 : w__4;
  wire [4-1:0] w__6;
  assign w__6 = cnt_r + 4'd1;
  wire [1-1:0] w__7;
  assign w__7 = w__6 == 4'd10;
  wire [1-1:0] w__8;
  assign w__8 = done_r ? 1'd1 : w__7;
endmodule
